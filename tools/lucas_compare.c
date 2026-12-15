/* 仅用于公开证书基准。相同批次复用 OpenSSL 模数上下文和已经解码的指数。 */
#include <openssl/bn.h>
#include <stdint.h>

/* 第零项为输入底数，第 i+1 项为第 parents[i] 项的 powers[i] 次幂。 */
int compare_batch(const unsigned char *mod, int size, const unsigned char *bases,
                  int count, const int *parents, const unsigned char *powers,
                  int steps, const int *slots, int width, unsigned char *out) {
    if (size <= 0 || count < 1 || steps < 0 || steps > 64 || width < 1 ||
        width > 64 || (size_t)count > SIZE_MAX / size / width)
        return 0;
    for (int i = 0; i < steps; ++i)
        if (parents[i] < 0 || parents[i] > i)
            return 0;
    for (int i = 0; i < width; ++i)
        if (slots[i] < 0 || slots[i] > steps)
            return 0;

    int ok = 0;
    BN_CTX *ctx = BN_CTX_new();
    BN_MONT_CTX *mont = BN_MONT_CTX_new();
    BIGNUM *n = BN_bin2bn(mod, size, NULL);
    BIGNUM *v[65] = {0}, *e[64] = {0};
    if (!ctx || !mont || !n || !BN_MONT_CTX_set(mont, n, ctx))
        goto done;
    for (int i = 0; i <= steps; ++i)
        if (!(v[i] = BN_new()))
            goto done;
    for (int i = 0; i < steps; ++i)
        if (!(e[i] = BN_bin2bn(powers + (size_t)i * size, size, NULL)))
            goto done;
    for (size_t k = 0; k < (size_t)count; ++k) {
        if (!BN_bin2bn(bases + k * size, size, v[0]))
            goto done;
        for (int i = 0; i < steps; ++i)
            if (!BN_mod_exp_mont(v[i+1], v[parents[i]], e[i], n, ctx, mont))
                goto done;
        for (int i = 0; i < width; ++i)
            if (BN_bn2binpad(v[slots[i]], out + (k * width + i) * size, size) != size)
                goto done;
    }
    ok = 1;
done:
    for (int i = 0; i <= steps; ++i)
        BN_free(v[i]);
    for (int i = 0; i < steps; ++i)
        BN_free(e[i]);
    BN_free(n);
    BN_MONT_CTX_free(mont);
    BN_CTX_free(ctx);
    return ok;
}
