/* 公开证书专用。先写单赋值下标，再按最后一次使用回收大整数槽位。 */
#include <openssl/bn.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_TARGETS = 16, MAX_BYTES = 2048, MAX_STEPS = 131072 };

typedef struct {
    int *parents;
    int cap, n, squares, failed, compact;
} Builder;

static int add(Builder *b, int i, int j) {
    if (!i || !j) return i + j;
    if (b->n >= b->cap) {
        b->failed = 1;
        return 0;
    }
    b->parents[2*b->n] = i;
    b->parents[2*b->n+1] = j;
    b->squares += i == j;
    return ++b->n + 1;
}

/* 指数按小端字节存储。按高位优先取不重叠的奇数窗口。 */
static int windows(const unsigned char *x, int bits, int bound, unsigned char *digits,
                   int *height, int *peak) {
    int n = 0;
    int w = 32 - __builtin_clz((unsigned)bound);
    *height = *peak = 0;
    for (int i = bits-1; i >= 0;) {
        int offset = i/8;
        unsigned head = x[offset] & ((2u << (i%8))-1);
        if (!head) {
            i = offset*8 - 1;
            continue;
        }
        i = offset*8 + 31 - __builtin_clz(head);
        int lo = i+1 > w ? i+1-w : 0;
        unsigned part = x[lo/8];
        if (lo/8 < i/8) part |= (unsigned)x[lo/8+1] << 8;
        part = (part >> (lo%8)) & ((1u << (i-lo+1))-1);
        if (part > (unsigned)bound) {
            part >>= 1;
            ++lo;
        }
        int zeros = __builtin_ctz(part);
        part >>= zeros;
        lo += zeros;
        if (!n++) *height = lo;
        if ((int)part > *peak) *peak = (int)part;
        if (digits) digits[lo] = (unsigned char)part;
        i = lo-1;
    }
    return n;
}

/* 字典中的 d 分拆为 left[d] 和 d-left[d]。逆序传播各桶时不需保存整条平方链。 */
typedef struct {
    int pos, cost, next;
    unsigned char digit;
} Point;

static void prepare(unsigned char *left, int d) {
    if (d <= 1 || left[d]) return;
    /* 优先使用已有的一对数字，缺失时仅补足到最近的已知奇数的距离。 */
    for (int a = 1; a <= d/2; ++a)
        if ((a == 1 || left[a]) && (d-a == 1 || left[d-a])) {
            left[d] = (unsigned char)a;
            return;
        }
    int x = d/2;
    if (d % 2) {
        x = d-2;
        while (x > 1 && !left[x]) x -= 2;
    }
    prepare(left, x);
    prepare(left, d-x);
    left[d] = (unsigned char)x;
}

/* 固定其余目标的最高位移，从低位到高位枚举所有不超过八位的奇数窗口。
   先按数字使用频率估价，再按实际字典指令数决定是否采用。 */
static void refine(int bits, const unsigned char *x, unsigned char *digits, int floor,
                   int *high, int *price, unsigned char *saved) {
    Point *p = malloc((size_t)bits * sizeof *p);
    if (!p) return;
    int n = 0;
    for (int i = 0; i < bits; ++i)
        if (x[i/8] & (1u << (i%8))) p[n++].pos = i;
    int best = *price + (*high > floor ? *high : floor);
    int w = 1;
    while (w < 7 && (1 << (w+4)) <= p[n-1].pos+1) ++w;
    for (int initial = w-1; initial <= w+1; ++initial) {
        int penalty[256], prev = -1;
        for (int d = 1; d < 256; ++d) penalty[d] = d < (1 << initial) ? 0 : 95;
        for (int iter = 0; iter < 5; ++iter) {
            for (int i = n-1; i >= 0; --i) {
                int digit = 0, pos = p[i].pos;
                p[i].cost = INT32_MAX;
                for (int j = i; j < n && p[j].pos-pos < 8; ++j) {
                    digit |= 1 << (p[j].pos-pos);
                    int tail = j+1 < n ? p[j+1].cost : 100*(pos > floor ? pos : floor);
                    int cost = tail + 100 + penalty[digit];
                    if (cost <= p[i].cost) {
                        p[i].cost = cost;
                        p[i].digit = (unsigned char)digit;
                        p[i].next = j+1;
                    }
                }
            }
            int freq[256] = {0}, k = 0, h = 0, distinct = 0;
            for (int i = 0; i < n; i = p[i].next) {
                ++k;
                h = p[i].pos;
                if (!freq[p[i].digit]++ && p[i].digit > 1) ++distinct;
            }
            int base = (h > floor ? h : floor) + k-1;
            if (base + distinct < best) {
                unsigned char left[256] = {0};
                int len = 0;
                for (int d = 3; d < 256; d += 2)
                    if (freq[d]) prepare(left, d);
                for (int d = 2; d < 256; ++d) len += left[d] != 0;
                if (base + len < best) {
                    best = base + len;
                    *price = k-1 + len;
                    *high = h;
                    memcpy(saved, left, 256);
                    memset(digits, 0, (size_t)bits);
                    for (int i = 0; i < n; i = p[i].next) digits[p[i].pos] = p[i].digit;
                }
            }
            if (p[0].cost == prev) break;
            prev = p[0].cost;
            for (int d = 3; d < 256; d += 2) penalty[d] = freq[d] ? 100/freq[d] : 101;
            penalty[1] = 0;
        }
    }
    free(p);
}

/* 同一块的所有目标共用一条平方链。每个位移用完即送入对应的桶。 */
static int block(Builder *b, int start, int size, int count, const unsigned char *exps,
                 int *out) {
    const int bits = 8 * size;
    unsigned char *digits = calloc((size_t)count, bits);
    if (!digits) return 0;
    int buckets[MAX_TARGETS][256] = {{0}}, tops[MAX_TARGETS], height = 0;
    int highs[MAX_TARGETS], prices[MAX_TARGETS];
    unsigned char splits[MAX_TARGETS][256] = {{0}};
    int limit = b->n;
    for (int t = 0; t < count; ++t) {
        const unsigned char *x = exps + t*size;
        int bound = 1, best = INT32_MAX, high, peak;
        int len = bits;
        while (len && !(x[(len-1)/8] & (1u << ((len-1)%8)))) --len;
        if (!len) {
            free(digits);
            return 0;
        }
        /* 先试整个位宽，再在胜出范围内压低最大奇数。首轮也给出二进制保底。 */
        for (int pass = 0; pass < 2; ++pass) {
            int d = pass ? bound-2 : 1;
            for (int iter = 0; iter < (pass ? 4 : 8) && d > 0; ++iter) {
                int k = windows(x, len, d, NULL, &high, &peak);
                int cost = high + k-1 + (peak == 1 ? 0 : peak/2+1);
                if (cost < best) {
                    bound = peak;
                    best = cost;
                }
                if (!pass && d >= 7 && (d+1)/2 > best-len+9) break;
                d = pass ? peak-2 : 2*d+1;
            }
        }
        windows(x, len, bound, digits + t*bits, &high, &peak);
        highs[t] = high;
        tops[t] = peak/2;
        prices[t] = best-high;
    }
    int original = b->n;
    for (int t = 0; t < count; ++t) {
        original += prices[t];
        if (highs[t] > height) height = highs[t];
    }
    original += height;
    height = 0;
    for (int t = 0; t < count; ++t) {
        if (b->compact) {
            int floor = 0;
            for (int j = 0; j < count; ++j)
                if (j != t && highs[j] > floor) floor = highs[j];
            int before = prices[t] + (highs[t] > floor ? highs[t] : floor);
            refine(bits, exps+t*size, digits+t*bits, floor, &highs[t], &prices[t], splits[t]);
            if (prices[t] + (highs[t] > floor ? highs[t] : floor) < before) tops[t] = -1;
        }
        if (highs[t] > height) height = highs[t];
        limit += prices[t];
    }
    int power = start;
    for (int pos = 0; pos <= height; ++pos) {
        if (pos) power = add(b, power, power);
        for (int t = 0; t < count; ++t) {
            int d = digits[t*bits+pos];
            if (d) {
                int j = tops[t] < 0 ? d : d/2;
                buckets[t][j] = add(b, buckets[t][j], power);
            }
        }
    }
    free(digits);
    for (int t = 0; t < count; ++t) {
        if (tops[t] < 0) {
            for (int d = 255; d >= 2; --d) {
                int a = splits[t][d], v = buckets[t][d];
                if (!v) continue;
                if (a <= 0 || a >= d) return 0;
                buckets[t][a] = add(b, buckets[t][a], v);
                buckets[t][d-a] = add(b, buckets[t][d-a], v);
            }
            out[t] = buckets[t][1];
            continue;
        }
        int suffix = 0, weighted = 0;
        for (int j = tops[t]; j > 0; --j) {
            suffix = add(b, suffix, buckets[t][j]);
            weighted = add(b, weighted, suffix);
        }
        int total = add(b, suffix, buckets[t][0]);
        int twice = add(b, weighted, weighted);
        out[t] = add(b, total, twice);
    }
    return !b->failed && b->n <= limit + height && limit + height <= original;
}

/* 相邻的同起点目标组成一块。返回逻辑指令，便于独立审计。 */
static int compile_mode(int compact, int size, int count, const int *src, const unsigned char *exps,
                  int cap, int *parents, int *slots, int *squares) {
    if (size < 1 || size > MAX_BYTES || count < 1 || count > MAX_TARGETS ||
        cap < 0 || cap > MAX_STEPS) return -1;
    Builder b = {parents, cap, 0, 0, 0, compact};
    slots[0] = 1;
    for (int i = 0; i < count;) {
        if (src[i] < 0 || src[i] > i) return -1;
        int j = i+1;
        while (j < count && src[j] == src[i]) ++j;
        if (!block(&b, slots[src[i]], size, j-i, exps+i*size, slots+i+1)) return -1;
        i = j;
    }
    *squares = b.squares;
    return b.n;
}

int lucas_compile(int size, int count, const int *src, const unsigned char *exps,
                  int cap, int *parents, int *slots, int *squares) {
    return compile_mode(0, size, count, src, exps, cap, parents, slots, squares);
}

int lucas_compact(int size, int count, const int *src, const unsigned char *exps,
                  int cap, int *parents, int *slots, int *squares) {
    return compile_mode(1, size, count, src, exps, cap, parents, slots, squares);
}

/* 检查每个前驱并计算最后使用位置，保留所有输出到末尾。目的槽与输入分离。 */
int lucas_lower(int steps, const int *parents, int count, const int *slots,
                int *ops, int *outputs) {
    if (steps < 0 || steps > MAX_STEPS || count < 1 || count > MAX_TARGETS) return -1;
    int *mem = calloc((size_t)(steps+2)*3, sizeof(int));
    if (!mem) return -1;
    int *last = mem, *map = last+steps+2, *pool = map+steps+2;
    int top = 0, used = 1;
    for (int t = 0; t < 2*steps; ++t) {
        if (parents[t] < 1 || parents[t] > t/2+1) goto bad;
        last[parents[t]] = t/2+2;
    }
    for (int j = 0; j < count; ++j) {
        if (slots[j] < 1 || slots[j] > steps+1) goto bad;
        last[slots[j]] = steps+2;
    }
    map[1] = 0;
    for (int k = 0; k < steps; ++k) {
        int i = parents[2*k], j = parents[2*k+1], d = k+2;
        map[d] = top ? pool[--top] : used++;
        ops[3*k] = map[i];
        ops[3*k+1] = map[j];
        ops[3*k+2] = map[d];
        if (last[i] == d) pool[top++] = map[i];
        if (j != i && last[j] == d) pool[top++] = map[j];
        if (!last[d]) pool[top++] = map[d];
    }
    for (int j = 0; j < count; ++j) outputs[j] = map[slots[j]];
    free(mem);
    return used;
bad:
    free(mem);
    return -1;
}

/* 构链时从指数 1 精确重放加法，执行时使用同一组槽位在 Montgomery 域重放。 */
int lucas_stream(int verify, int size, const unsigned char *mod, const unsigned char *bases,
                 int count, int steps, const int *ops, int regs, int width,
                 const int *slots, unsigned char *out) {
    if (size < 1 || size > MAX_BYTES || count < 1 || steps < 0 || steps > MAX_STEPS ||
        regs < 1 || regs > steps+1 || width < 1 || width > MAX_TARGETS ||
        (size_t)count > SIZE_MAX / size / width) return 0;
    for (int k = 0; k < 3*steps; ++k)
        if (ops[k] < 0 || ops[k] >= regs) return 0;
    for (int k = 0; k < width; ++k)
        if (slots[k] < 0 || slots[k] >= regs) return 0;
    int ok = 0;
    BN_CTX *ctx = BN_CTX_new();
    BN_MONT_CTX *mont = BN_MONT_CTX_new();
    BIGNUM *n = BN_bin2bn(mod, size, NULL), *tmp = BN_new();
    BIGNUM **v = calloc((size_t)regs, sizeof *v);
    if (!ctx || !mont || !tmp || !n || !v) goto done;
    if (!verify && !BN_MONT_CTX_set(mont, n, ctx)) goto done;
    BN_CTX_start(ctx);
    for (int i = 0; i < regs; ++i)
        if (!(v[i] = BN_CTX_get(ctx))) goto end;
    for (size_t b = 0; b < (size_t)count; ++b) {
        if (verify) {
            if (!BN_one(v[0])) goto end;
        } else if (!BN_bin2bn(bases+b*size, size, tmp) ||
                   !BN_to_montgomery(v[0], tmp, mont, ctx)) goto end;
        for (int i = 0; i < steps; ++i) {
            const int *p = ops + 3*i;
            if (verify) {
                if (!BN_add(v[p[2]], v[p[0]], v[p[1]])) goto end;
            } else if (!BN_mod_mul_montgomery(v[p[2]], v[p[0]], v[p[1]], mont, ctx)) goto end;
        }
        for (int j = 0; j < width; ++j) {
            BIGNUM *z = v[slots[j]];
            if (!verify) {
                if (!BN_from_montgomery(tmp, z, mont, ctx)) goto end;
                z = tmp;
            }
            if (BN_bn2binpad(z, out+(b*width+j)*size, size) != size) goto end;
        }
    }
    ok = 1;
end:
    BN_CTX_end(ctx);
done:
    free(v);
    BN_free(n);
    BN_free(tmp);
    BN_MONT_CTX_free(mont);
    BN_CTX_free(ctx);
    return ok;
}
