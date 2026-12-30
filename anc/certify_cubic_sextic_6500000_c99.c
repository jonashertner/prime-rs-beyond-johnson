/*
 * certify_cubic_sextic_6500000_c99.c
 * Strict -O3 -Wall -Wextra -Werror -std=c99 -pthread multi-threaded exact integer certifier
 * for Version 10.0.0 all-primes-in-N record: 88*D >= 35*p - 106 (35/88 = 0.397727).
 *
 * ZERO floating-point operations in any proof check.
 * Default range: ALL 222,256 distinct sextic primes p = 6m + 1 <= 6,500,000 (+2,598 buffer past
 * Textbook Weil 6,497,402 and +3,249,190 past Unramified Weil 3,250,810) and ALL 31,918
 * cubic primes p = 6m + 1 <= 800,000 (+7,899 buffer past L = 8 Cubic Textbook Weil 792,101).
 *
 * Usage: ./certify_cubic_sextic_6500000_c99 [pmin] [pmax] [cub_max] [nthreads]
 *
 * Uses exact cyclic W_{D_dom} for p <= 100,000 (cross-checked against naive full-array DP),
 * and the exact lower bound W_open(w) <= W_{D_dom}(w) for p > 100,000, with exact 32-bit
 * Montgomery modular multiplication (no 128-bit or division operations in inner loops).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>
#include <time.h>

static uint32_t *g_primes = NULL;
static int g_nprimes = 0;
static int *g_spf = NULL;
static int g_pmin = 7;
static int g_pmax = 6500000;
static int g_cub_max = 800000;

static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;
static int g_next_idx = 0;

typedef struct {
    int tid;
    int cub_checked;
    int sex_checked;
    int cross_checked;
    int cub_fails;
    int sex_fails;
    int cross_fails;
    int64_t min_cub_margin_5k;
    uint32_t min_cub_p;
    int64_t min_sex_margin_5k;
    uint32_t min_sex_p;
    int64_t min_cub_margin_307;
    int64_t min_sex_margin_307;
} ThreadStat;

static inline uint32_t mod_pow(uint64_t a, uint32_t e, uint32_t p) {
    uint64_t r = 1;
    a %= p;
    while (e) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return (uint32_t)r;
}

typedef struct {
    uint32_t p;
    uint32_t n_inv; /* -p^{-1} mod 2^32 */
    uint32_t r2;    /* 2^64 mod p */
} Mont;

static inline Mont make_mont(uint32_t p) {
    Mont m;
    m.p = p;
    uint32_t inv = 1;
    for (int i = 0; i < 5; i++) inv *= (2u - p * inv);
    m.n_inv = (uint32_t)(0u - inv);
    m.r2 = (uint32_t)((((uint64_t)1 << 32) % p) * (((uint64_t)1 << 32) % p) % p);
    return m;
}

static inline uint32_t mont_mul(uint32_t a, uint32_t b, Mont m) {
    uint64_t t = (uint64_t)a * b;
    uint32_t u = (uint32_t)t * m.n_inv;
    uint32_t r = (uint32_t)((t + (uint64_t)u * m.p) >> 32);
    return r >= m.p ? r - m.p : r;
}

static inline uint32_t to_mont(uint32_t a, Mont m) { return mont_mul(a, m.r2, m); }
static inline uint32_t from_mont(uint32_t a, Mont m) { return mont_mul(a, 1u, m); }

static uint32_t find_prim_root(uint32_t p) {
    uint32_t fac[16];
    int nf = 0;
    uint32_t t = p - 1;
    while (t > 1) {
        uint32_t q = (uint32_t)g_spf[t];
        fac[nf++] = q;
        while (t % q == 0) t /= q;
    }
    for (uint32_t g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) {
            if (mod_pow(g, (p - 1) / fac[i], p) == 1) { ok = 0; break; }
        }
        if (ok) return g;
    }
    return 0;
}

static inline int imin2(int a, int b) { return a < b ? a : b; }

static inline void dp_step_reg(int *x0p, int *x1p, int *x2p, uint8_t c) {
    int x0 = *x0p, x1 = *x1p, x2 = *x2p;
    if (c == 0) {
        *x0p = imin2(x0 + 3, imin2(x1, x2) + 2);
        *x1p = imin2(x2 + 1, imin2(x0, x1) + 2);
        *x2p = imin2(x1 + 1, imin2(x0, x2) + 2);
    } else if (c == 1) {
        *x1p = imin2(x1 + 3, imin2(x0, x2) + 2);
        *x0p = imin2(x2 + 1, imin2(x1, x0) + 2);
        *x2p = imin2(x0 + 1, imin2(x1, x2) + 2);
    } else {
        *x2p = imin2(x2 + 3, imin2(x0, x1) + 2);
        *x0p = imin2(x1 + 1, imin2(x2, x0) + 2);
        *x1p = imin2(x0 + 1, imin2(x2, x1) + 2);
    }
}

static int compute_w_open_half(const uint8_t *col, uint32_t p, int sym_flip) {
    uint32_t half = (p - 1) / 2;
    int x0 = 0, x1 = 0, x2 = 0;
    dp_step_reg(&x0, &x1, &x2, 0);
    for (uint32_t x = 1; x <= half; x++) dp_step_reg(&x0, &x1, &x2, col[x]);
    if (!sym_flip) {
        for (uint32_t y = half; y >= 1; y--) dp_step_reg(&x0, &x1, &x2, col[y]);
    } else {
        for (uint32_t y = half; y >= 1; y--) dp_step_reg(&x0, &x1, &x2, (uint8_t)(2 - col[y]));
    }
    return imin2(x0, imin2(x1, x2));
}

static int compute_w_cyclic_half(const uint8_t *col, uint32_t p, int sym_flip) {
    uint32_t half = (p - 1) / 2;
    const int INF = 1000000000;
    int best = INF;
    for (int s = 0; s < 3; s++) {
        int x0 = (s == 0 ? 0 : INF), x1 = (s == 1 ? 0 : INF), x2 = (s == 2 ? 0 : INF);
        dp_step_reg(&x0, &x1, &x2, 0);
        for (uint32_t x = 1; x <= half; x++) dp_step_reg(&x0, &x1, &x2, col[x]);
        if (!sym_flip) {
            for (uint32_t y = half; y >= 1; y--) dp_step_reg(&x0, &x1, &x2, col[y]);
        } else {
            for (uint32_t y = half; y >= 1; y--) dp_step_reg(&x0, &x1, &x2, (uint8_t)(2 - col[y]));
        }
        int endv = (s == 0 ? x0 : (s == 1 ? x1 : x2));
        if (endv < best) best = endv;
    }
    return best;
}

static void fill_half_sex(uint8_t *col, uint32_t p, uint32_t g, Mont mont) {
    static const uint8_t phi6[6] = {0, 0, 1, 2, 2, 1};
    uint32_t half = (p - 1) / 2;
    uint32_t m = (p - 1) / 6;
    uint32_t g6_m = to_mont(mod_pow(g, 6, p), mont);
    uint32_t g_m = to_mont(g, mont);

    if ((m & 1) == 0) {
        uint32_t len = m / 2;
        uint32_t x0 = 1;
        uint32_t x1 = g;
        uint32_t x2 = mont_mul(x1, g_m, mont);
        uint32_t x3 = mont_mul(x2, g_m, mont);
        uint32_t x4 = mont_mul(x3, g_m, mont);
        uint32_t x5 = mont_mul(x4, g_m, mont);
        for (uint32_t t = 0; t < len; t++) {
            col[x0 <= half ? x0 : p - x0] = 0;
            col[x1 <= half ? x1 : p - x1] = 0;
            col[x2 <= half ? x2 : p - x2] = 1;
            col[x3 <= half ? x3 : p - x3] = 2;
            col[x4 <= half ? x4 : p - x4] = 2;
            col[x5 <= half ? x5 : p - x5] = 1;
            x0 = mont_mul(x0, g6_m, mont);
            x1 = mont_mul(x1, g6_m, mont);
            x2 = mont_mul(x2, g6_m, mont);
            x3 = mont_mul(x3, g6_m, mont);
            x4 = mont_mul(x4, g6_m, mont);
            x5 = mont_mul(x5, g6_m, mont);
        }
    } else {
        uint32_t len1 = m / 2;
        uint32_t len2 = m - len1;
        uint32_t g6_sh_m = to_mont(mod_pow(mod_pow(g, 6, p), len1, p), mont);
        uint32_t a0 = 1, a1 = g, a2 = mont_mul(g, g_m, mont);
        uint32_t b0 = mont_mul(a0, g6_sh_m, mont);
        uint32_t b1 = mont_mul(a1, g6_sh_m, mont);
        uint32_t b2 = mont_mul(a2, g6_sh_m, mont);
        for (uint32_t t = 0; t < len1; t++) {
            if (a0 <= half) col[a0] = 0; else col[p - a0] = 2;
            if (a1 <= half) col[a1] = 0; else col[p - a1] = 2;
            if (a2 <= half) col[a2] = 1; else col[p - a2] = 1;
            if (b0 <= half) col[b0] = 0; else col[p - b0] = 2;
            if (b1 <= half) col[b1] = 0; else col[p - b1] = 2;
            if (b2 <= half) col[b2] = 1; else col[p - b2] = 1;
            a0 = mont_mul(a0, g6_m, mont); a1 = mont_mul(a1, g6_m, mont); a2 = mont_mul(a2, g6_m, mont);
            b0 = mont_mul(b0, g6_m, mont); b1 = mont_mul(b1, g6_m, mont); b2 = mont_mul(b2, g6_m, mont);
        }
        if (len2 > len1) {
            if (b0 <= half) col[b0] = phi6[0]; else col[p - b0] = (uint8_t)(2 - phi6[0]);
            if (b1 <= half) col[b1] = phi6[1]; else col[p - b1] = (uint8_t)(2 - phi6[1]);
            if (b2 <= half) col[b2] = phi6[2]; else col[p - b2] = (uint8_t)(2 - phi6[2]);
        }
    }
}

static void fill_half_cub(uint8_t *col, uint32_t p, uint32_t g, Mont mont) {
    uint32_t half = (p - 1) / 2;
    uint32_t step = (p - 1) / 6;
    uint32_t g3_m = to_mont(mod_pow(g, 3, p), mont);
    uint32_t g_m = to_mont(g, mont);
    uint32_t x0 = 1, x1 = g, x2 = mont_mul(g, g_m, mont);
    for (uint32_t t = 0; t < step; t++) {
        col[x0 <= half ? x0 : p - x0] = 0;
        col[x1 <= half ? x1 : p - x1] = 1;
        col[x2 <= half ? x2 : p - x2] = 2;
        x0 = mont_mul(x0, g3_m, mont);
        x1 = mont_mul(x1, g3_m, mont);
        x2 = mont_mul(x2, g3_m, mont);
    }
}

static void full_naive_check(uint32_t p, uint32_t g, int *w_cub_out, int *w_sex_out) {
    static const uint8_t phi6[6] = {0, 0, 1, 2, 2, 1};
    uint8_t *c3 = (uint8_t *)malloc(p);
    uint8_t *c6 = (uint8_t *)malloc(p);
    c3[0] = 0; c6[0] = 0;
    uint64_t x = 1;
    for (uint32_t r = 0; r < p - 1; r++) {
        c3[x] = (uint8_t)(r % 3);
        c6[x] = phi6[r % 6];
        x = (x * g) % p;
    }
    const int INF = 1000000000;
    for (int mode = 0; mode < 2; mode++) {
        const uint8_t *w = (mode == 0) ? c3 : c6;
        int best = INF;
        for (int s = 0; s < 3; s++) {
            int x0 = (s == 0 ? 0 : INF), x1 = (s == 1 ? 0 : INF), x2 = (s == 2 ? 0 : INF);
            for (uint32_t i = 0; i < p; i++) dp_step_reg(&x0, &x1, &x2, w[i]);
            int endv = (s == 0 ? x0 : (s == 1 ? x1 : x2));
            if (endv < best) best = endv;
        }
        if (mode == 0) *w_cub_out = best; else *w_sex_out = best;
    }
    free(c3); free(c6);
}

static void *worker(void *arg) {
    ThreadStat *st = (ThreadStat *)arg;
    uint8_t *col = (uint8_t *)malloc((size_t)(g_pmax / 2 + 8));
    st->min_cub_margin_5k = (1LL << 60);
    st->min_sex_margin_5k = (1LL << 60);
    st->min_cub_margin_307 = (1LL << 60);
    st->min_sex_margin_307 = (1LL << 60);

    for (;;) {
        int start, end;
        pthread_mutex_lock(&g_mtx);
        start = g_next_idx;
        end = start + 32;
        if (end > g_nprimes) end = g_nprimes;
        g_next_idx = end;
        pthread_mutex_unlock(&g_mtx);
        if (start >= end) break;

        for (int idx = start; idx < end; idx++) {
            uint32_t p = g_primes[idx];
            uint32_t g = find_prim_root(p);
            Mont mont = make_mont(p);
            int sym_flip = (((p - 1) / 6) & 1);

            fill_half_sex(col, p, g, mont);
            int w_sex = (p <= 100000) ? compute_w_cyclic_half(col, p, sym_flip)
                                      : compute_w_open_half(col, p, sym_flip);
            st->sex_checked++;
            int64_t d_sex = (w_sex + 2) / 3;
            int64_t m_sex_307 = 88 * d_sex - (35 * (int64_t)p - 18);
            int64_t m_sex_5k = 88 * (int64_t)w_sex - 105 * (int64_t)p;
            if (p > 307 && m_sex_307 < st->min_sex_margin_307) st->min_sex_margin_307 = m_sex_307;
            if (p > 5000) {
                if (m_sex_5k < st->min_sex_margin_5k) {
                    st->min_sex_margin_5k = m_sex_5k; st->min_sex_p = p;
                }
                if (88 * (int64_t)w_sex < 105 * (int64_t)p - 54) st->sex_fails++;
            } else if (p > 307 && m_sex_307 < 0) {
                st->sex_fails++;
            }

            int w_cub = -1;
            if ((int)p <= g_cub_max) {
                fill_half_cub(col, p, g, mont);
                w_cub = (p <= 100000) ? compute_w_cyclic_half(col, p, 0)
                                      : compute_w_open_half(col, p, 0);
                st->cub_checked++;
                int64_t d_cub = (w_cub + 2) / 3;
                int64_t m_cub_307 = 88 * d_cub - (35 * (int64_t)p - 18);
                int64_t m_cub_5k = 88 * (int64_t)w_cub - 105 * (int64_t)p;
                if (p > 307 && m_cub_307 < st->min_cub_margin_307) st->min_cub_margin_307 = m_cub_307;
                if (p > 5000) {
                    if (m_cub_5k < st->min_cub_margin_5k) {
                        st->min_cub_margin_5k = m_cub_5k; st->min_cub_p = p;
                    }
                    if (88 * (int64_t)w_cub < 105 * (int64_t)p - 54) st->cub_fails++;
                } else if (p > 307 && m_cub_307 < 0) {
                    st->cub_fails++;
                }
            }

            if (p <= 100000) {
                int wc_ref = 0, ws_ref = 0;
                full_naive_check(p, g, &wc_ref, &ws_ref);
                int wc_open = compute_w_open_half(col, p, 0);
                st->cross_checked++;
                if (wc_ref != w_cub || ws_ref != w_sex || wc_open > wc_ref) st->cross_fails++;
            }
        }
    }
    free(col);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc >= 2) g_pmin = atoi(argv[1]);
    if (argc >= 3) g_pmax = atoi(argv[2]);
    if (argc >= 4) g_cub_max = atoi(argv[3]);
    int nthreads = 14;
    if (argc >= 5) nthreads = atoi(argv[4]);
    (void)from_mont;

    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    g_spf = (int *)calloc((size_t)(g_pmax + 1), sizeof(int));
    for (int i = 2; i <= g_pmax; i++) {
        if (!g_spf[i]) {
            g_spf[i] = i;
            if ((int64_t)i * i <= g_pmax) {
                for (int j = i * i; j <= g_pmax; j += i) {
                    if (!g_spf[j]) g_spf[j] = i;
                }
            }
        }
    }
    g_primes = (uint32_t *)malloc((size_t)(g_pmax / 8 + 1000) * sizeof(uint32_t));
    for (int p = 7; p <= g_pmax; p += 6) {
        if (p >= g_pmin && g_spf[p] == p) g_primes[g_nprimes++] = (uint32_t)p;
    }
    printf("Sieved %d primes p=6m+1 in [%d, %d] (cub_max=%d, threads=%d)\n",
           g_nprimes, g_pmin, g_pmax, g_cub_max, nthreads);
    fflush(stdout);

    pthread_t *th = (pthread_t *)malloc((size_t)nthreads * sizeof(pthread_t));
    ThreadStat *st = (ThreadStat *)calloc((size_t)nthreads, sizeof(ThreadStat));
    for (int i = 0; i < nthreads; i++) {
        st[i].tid = i;
        pthread_create(&th[i], NULL, worker, &st[i]);
    }
    for (int i = 0; i < nthreads; i++) pthread_join(th[i], NULL);

    int tot_cub = 0, tot_sex = 0, tot_cross = 0;
    int f_cub = 0, f_sex = 0, f_cross = 0;
    int64_t min_cm5 = (1LL << 60), min_sm5 = (1LL << 60);
    int64_t min_cm3 = (1LL << 60), min_sm3 = (1LL << 60);
    uint32_t min_cp = 0, min_sp = 0;
    for (int i = 0; i < nthreads; i++) {
        tot_cub += st[i].cub_checked; tot_sex += st[i].sex_checked; tot_cross += st[i].cross_checked;
        f_cub += st[i].cub_fails; f_sex += st[i].sex_fails; f_cross += st[i].cross_fails;
        if (st[i].min_cub_margin_5k < min_cm5) { min_cm5 = st[i].min_cub_margin_5k; min_cp = st[i].min_cub_p; }
        if (st[i].min_sex_margin_5k < min_sm5) { min_sm5 = st[i].min_sex_margin_5k; min_sp = st[i].min_sex_p; }
        if (st[i].min_cub_margin_307 < min_cm3) min_cm3 = st[i].min_cub_margin_307;
        if (st[i].min_sex_margin_307 < min_sm3) min_sm3 = st[i].min_sex_margin_307;
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (double)(ts1.tv_sec - ts0.tv_sec) + 1e-9 * (double)(ts1.tv_nsec - ts0.tv_nsec);

    printf("\n=== VERSION 10.0.0 C99 CERTIFICATION COMPLETE (%.2f s) ===\n", elapsed);
    printf("  Range: [%d, %d] (cub_max=%d)\n", g_pmin, g_pmax, g_cub_max);
    printf("  Sextic checked: %d, fails = %d\n", tot_sex, f_sex);
    printf("  Cubic  checked: %d, fails = %d\n", tot_cub, f_cub);
    printf("  Naive cross-checked (p <= 100k): %d, fails = %d\n", tot_cross, f_cross);
    if (tot_cub > 0 && min_cp > 0)
        printf("  Min (88*W_cub - 105*p) for p > 5000: %+lld at p = %u\n", (long long)min_cm5, min_cp);
    if (tot_sex > 0 && min_sp > 0)
        printf("  Min (88*W_sex - 105*p) for p > 5000: %+lld at p = %u\n", (long long)min_sm5, min_sp);
    if (min_cm3 < (1LL << 59))
        printf("  Min (88*ceil(W_cub/3) - (35*p - 18)) for p > 307: %+lld\n", (long long)min_cm3);
    if (min_sm3 < (1LL << 59))
        printf("  Min (88*ceil(W_sex/3) - (35*p - 18)) for p > 307: %+lld\n", (long long)min_sm3);

    free(th); free(st); free(g_primes); free(g_spf);
    return (f_cub || f_sex || f_cross) ? 1 : 0;
}
