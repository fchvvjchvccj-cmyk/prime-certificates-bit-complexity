/* 只处理公开的证书数据。每个线程独占一组大整数，跨底数重复使用。 */
#include <openssl/bn.h>
#include <omp.h>
#include <stdint.h>
#include <stdlib.h>

static int worker(const BIGNUM *n, int size, const unsigned char *bases,
                  int count, const int *parents, int steps, const int *slots,
                  int width, unsigned char *out, int first, int stride) {
    int ok = 0;
    BN_CTX *ctx = BN_CTX_new();
    BN_MONT_CTX *mont = BN_MONT_CTX_new();
    BIGNUM **v = calloc((size_t)steps + 2, sizeof *v);
    BIGNUM *tmp = BN_new();
    if (!ctx || !mont || !v || !tmp || !BN_MONT_CTX_set(mont, n, ctx))
        goto done;
    for (int i = 1; i < steps + 2; ++i)
        if (!(v[i] = BN_new()))
            goto done;
    for (size_t k = first; k < (size_t)count; k += stride) {
        if (!BN_bin2bn(bases + k * size, size, tmp) ||
            !BN_to_montgomery(v[1], tmp, mont, ctx))
            goto done;
        for (int i = 0; i < steps; ++i) {
            const int *p = parents + 2 * (size_t)i;
            if (!BN_mod_mul_montgomery(v[i+2], v[p[0]], v[p[1]], mont, ctx))
                goto done;
        }
        for (int i = 0; i < width; ++i) {
            unsigned char *dest = out + (k * width + i) * size;
            if (!BN_from_montgomery(tmp, v[slots[i]], mont, ctx) ||
                BN_bn2binpad(tmp, dest, size) != size)
                goto done;
        }
    }
    ok = 1;
done:
    if (v)
        for (int i = 1; i < steps + 2; ++i)
            BN_free(v[i]);
    free(v);
    BN_free(tmp);
    BN_MONT_CTX_free(mont);
    BN_CTX_free(ctx);
    return ok;
}

/* 输入底数已在调用端归约。只导出检查所需的不同余数。 */
int lucas_batch(const unsigned char *mod, int size, const unsigned char *bases,
                int count, const int *parents, int steps, const int *slots,
                int width, unsigned char *out, int threads) {
    if (size <= 0 || count <= 0 || steps < 0 || steps > INT32_MAX - 2 ||
        width < 0 || threads < 1 || threads > count ||
        (size_t)count > SIZE_MAX / size / (width ? width : 1))
        return 0;
    for (int i = 0; i < steps; ++i) {
        const int *p = parents + 2 * (size_t)i;
        if (p[0] < 1 || p[1] < 1 || p[0] > i+1 || p[1] > i+1)
            return 0;
    }
    for (int i = 0; i < width; ++i)
        if (slots[i] < 2 || slots[i] > steps+1)
            return 0;
    BIGNUM *n = BN_bin2bn(mod, size, NULL);
    if (!n || !BN_is_odd(n) || BN_is_one(n)) {
        BN_free(n);
        return 0;
    }
    int ok = 1;
    #pragma omp parallel num_threads(threads) reduction(&:ok) if(threads > 1)
    {
        ok &= worker(n, size, bases, count, parents, steps, slots, width, out,
                     omp_get_thread_num(), omp_get_num_threads());
    }
    BN_free(n);
    return ok;
}
