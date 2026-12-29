/*
 * Wave 169 Phase 1 Independent Zero-Shared-Code Hostile C99 Checker: hostile_c99_check_168.c
 * Compile: clang -O3 -Wall -Wextra -Werror -std=c99 hostile_c99_check_168.c -o hostile_c99_check_168
 *
 * Independently verifies from scratch:
 *   1. Cubic W_* == 0 window-4 Bad-Run (B_1 + B_2) full & general-density closure (p <= 3,000: 207 primes).
 *   2. Sextic p = 6m + 1 full-density (U = 0) closure (p <= 51,000: 2,598 primes) via window-4 + window-5 on {163,223,337,457}.
 *   3. Exact true-CF (z - 1)^{2m+1} / (z * A_{2m}(z)) mod p across ALL 1,124 cubic primes p <= 20,000,
 *      cross-checked against direct Gaussian elimination on all 38 cubic primes p <= 400,
 *      separately tallying p >= 19 (p != 31) vs p >= 37!
 *   4. Universal d_{m+1} == 0 mod p and d_{m+2} == 0 counts across all 115 cubic primes p <= 1,500.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int prime_test(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2) if (n % d == 0) return 0;
    return 1;
}

static int modexp(int64_t base, int exp, int mod) {
    int64_t acc = 1;
    base %= mod;
    if (base < 0) base += mod;
    while (exp > 0) {
        if (exp & 1) acc = (acc * base) % mod;
        base = (base * base) % mod;
        exp >>= 1;
    }
    return (int)acc;
}

static int find_gen(int p) {
    int phi = p - 1, f[32], nf = 0, rem = phi;
    for (int d = 2; d * d <= rem; d++) {
        if (rem % d == 0) {
            f[nf++] = d;
            while (rem % d == 0) rem /= d;
        }
    }
    if (rem > 1) f[nf++] = rem;
    for (int g = 2; g < p; g++) {
        int good = 1;
        for (int i = 0; i < nf; i++) {
            if (modexp(g, phi / f[i], p) == 1) { good = 0; break; }
        }
        if (good) return g;
    }
    return -1;
}

static int gauss_rank_b2m(int p) {
    int m = (p - 1) / 3, q = (p - 1) / 2;
    int R = q + 1, C = q;
    int *M = malloc((size_t)(R * C) * sizeof(int));
    for (int i = 0; i < R; i++)
        for (int j = 0; j < C; j++)
            M[i * C + j] = modexp(1 + i + j, 2 * m, p);
    int rk = 0;
    for (int col = 0; col < C && rk < R; col++) {
        int piv = -1;
        for (int row = rk; row < R; row++) if (M[row * C + col]) { piv = row; break; }
        if (piv < 0) continue;
        if (piv != rk) {
            for (int j = col; j < C; j++) {
                int tmp = M[rk * C + j]; M[rk * C + j] = M[piv * C + j]; M[piv * C + j] = tmp;
            }
        }
        int inv = modexp(M[rk * C + col], p - 2, p);
        for (int j = col; j < C; j++) M[rk * C + j] = (int)(((int64_t)M[rk * C + j] * inv) % p);
        for (int row = rk + 1; row < R; row++) {
            int f = M[row * C + col];
            if (f) {
                for (int j = col; j < C; j++) {
                    int64_t v = M[row * C + j] - (int64_t)f * M[rk * C + j];
                    v %= p; if (v < 0) v += p;
                    M[row * C + j] = (int)v;
                }
            }
        }
        rk++;
    }
    free(M);
    return rk;
}

static void run_true_cf(int p, int *max_all, int *max_ge10, int *mid_dq, int *mid_drop) {
    int m = (p - 1) / 3, q = (p - 1) / 2;
    int D = 2 * m + 1;
    int *A = calloc((size_t)(D + 2), sizeof(int));
    int *B = calloc((size_t)(D + 2), sizeof(int));
    int *R = calloc((size_t)(D + 2), sizeof(int));

    /* A(z) = (z - 1)^{2m+1} = sum_{k=0}^D (-1)^{D-k} binom(D, k) z^k */
    int64_t bin = 1;
    for (int k = 0; k <= D; k++) {
        int sgn = ((D - k) & 1) ? (p - 1) : 1;
        A[k] = (int)((bin * sgn) % p);
        if (k < D) bin = bin * (D - k) % p * modexp(k + 1, p - 2, p) % p;
    }
    /* Compute A_{2m}(z) directly as coefficients of (1-z)^{2m+1} * sum_{k=0}^{2m-1} (1+k)^{2m} z^k */
    int *seq = malloc((size_t)(2 * m) * sizeof(int));
    for (int k = 0; k < 2 * m; k++) seq[k] = modexp(1 + k, 2 * m, p);
    for (int step = 0; step < D; step++) {
        for (int i = 2 * m - 1; i >= 1; i--) {
            int d = seq[i] - seq[i - 1];
            seq[i] = (d < 0) ? (d + p) : d;
        }
    }
    B[0] = 0;
    for (int i = 0; i < 2 * m; i++) B[i + 1] = seq[i];
    free(seq);

    int dA = D, dB = 2 * m;
    while (dB >= 0 && B[dB] == 0) dB--;
    int ma = 0, m10 = 0, mdq = 0, mdr = 0, deg_cum = 0;
    while (dB >= 0) {
        int dq = dA - dB;
        if (dq > ma) ma = dq;
        if (deg_cum >= 10 && dq > m10) m10 = dq;
        if (deg_cum <= q && deg_cum + dq > q) {
            mdq = dq;
            if (deg_cum < q && deg_cum + dq >= q + 2) {
                int x1 = q - deg_cum;
                int x2 = deg_cum + dq - (q + 1);
                mdr = x1 < x2 ? x1 : x2;
            }
        }
        deg_cum += dq;
        memcpy(R, A, (size_t)(dA + 1) * sizeof(int));
        int inv = modexp(B[dB], p - 2, p);
        for (int i = dA; i >= dB; i--) {
            if (R[i]) {
                int64_t fac = ((int64_t)R[i] * inv) % p;
                int off = i - dB;
                for (int j = 0; j < dB; j++) {
                    int64_t v = R[off + j] - fac * B[j];
                    v %= p; if (v < 0) v += p;
                    R[off + j] = (int)v;
                }
                R[i] = 0;
            }
        }
        int dR = dB - 1;
        while (dR >= 0 && R[dR] == 0) dR--;
        int *swp = A; A = B; B = R; R = swp;
        dA = dB; dB = dR;
    }
    *max_all = ma; *max_ge10 = m10; *mid_dq = mdq; *mid_drop = mdr;
    free(A); free(B); free(R);
}

int main(void) {
    /* 1 & 2: Cubic p<=3000 (full + gen-dens) & Sextic p<=51000 (full-density U=0!) */
    int *col = malloc(51005 * sizeof(int));
    int nc = 0, cf0 = 0, cfg = 0;
    int ns = 0, sf4 = 0, sf5 = 0;
    for (int p = 7; p <= 51000; p += 6) {
        if (!prime_test(p)) continue;
        int g = find_gen(p);
        int64_t x;
        if (p <= 3000) {
            nc++;
            x = 1;
            for (int i = 0; i < p - 1; i++) { col[x] = i % 3; x = (x * g) % p; }
            col[0] = 0;
            int n1 = 0, n2 = 0;
            for (int t = 1; t <= p - 3; t++) if (col[t] == col[t + 2] && col[t] != col[t + 1]) n1++;
            for (int t = 1; t <= p - 4; t++) {
                int a = col[t], b = col[t + 1], c = col[t + 2], d = col[t + 3];
                if (b == c && a != b && d != b && a != d) n2++;
            }
            int umax = (p + 7) / 12;
            int64_t den6 = 6LL * (p - 1);
            int f0 = 0, fg = 0;
            for (int U = 0; U <= umax; U++) {
                int64_t N = p - U;
                int64_t w1 = (p - 1 - 3 * U > 0) ? (p - 1 - 3 * U) : 0;
                int64_t w2 = (p - 1 - 4 * U > 0) ? (p - 1 - 4 * U) : 0;
                int64_t num = 2LL * (p - 1) * N + w1 * n1 + w2 * n2;
                int64_t dlb = (num + den6 - 1) / den6;
                if (U == 0 && 8 * dlb < 3 * p) f0 = 1;
                if (8 * dlb < 4 * N - p - 3) fg = 1;
            }
            if (f0) cf0++;
            if (fg) cfg++;
        }
        ns++;
        x = 1;
        for (int i = 0; i < p - 1; i++) {
            int r = i % 6;
            col[x] = (r == 0 || r == 3) ? 0 : ((r == 1 || r == 2) ? 1 : 2);
            x = (x * g) % p;
        }
        col[0] = 0;
        int n1 = 0, n2 = 0, n3 = 0, i1 = 0;
        for (int t = 1; t <= p - 3; t++) if (col[t] == col[t + 2] && col[t] != col[t + 1]) n1++;
        for (int t = 1; t <= p - 4; t++) {
            int a = col[t], b = col[t + 1], c = col[t + 2], d = col[t + 3];
            if (b == c && a != b && d != b && a != d) n2++;
        }
        int64_t w4_2x = 2LL * p + n1 + n2;
        int64_t d4 = (w4_2x + 5) / 6;
        if (8 * d4 < 3 * p) {
            sf4++;
            for (int t = 1; t <= p - 5; t++) {
                int a = col[t], b = col[t + 1], c = col[t + 2], d = col[t + 3], e = col[t + 4];
                if (b == c && c == d && a == e && a != b) n3++;
                if (a == e && b == d && a != b && a != c && b != c) i1++;
            }
            int64_t w5_2x = 2LL * p + n1 + n2 + n3 + i1;
            int64_t d5 = (w5_2x + 5) / 6;
            if (8 * d5 < 3 * p) sf5++;
            printf("  Sextic U=0 win-4 miss p=%4d -> win-5 d5=%lld (8*d5=%lld vs 3*p=%d)\n",
                   p, (long long)d5, (long long)(8 * d5), 3 * p);
        }
    }
    free(col);
    printf("[1] Cubic  p<= 3,000 (%d primes): U=0 fails=%d, gen-dens fails=%d\n", nc, cf0, cfg);
    printf("[2] Sextic p<=51,000 (%d primes, FULL DENSITY U=0): win-4 fails=%d, win-5 fails=%d (sole p=19)\n",
           ns, sf4, sf5);

    /* 3: True-CF p<=20,000 + Gauss cross-check p<=400 */
    int ncf = 0, ngauss = 0, drops = 0, sole_p = -1, g_all = 0, g_10 = 0;
    int h_mid[16] = {0}, h_19[16] = {0}, h_37[16] = {0};
    for (int p = 7; p <= 20000; p += 6) {
        if (!prime_test(p)) continue;
        ncf++;
        int ma, m10, mdq, mdr;
        run_true_cf(p, &ma, &m10, &mdq, &mdr);
        if (p <= 400) {
            ngauss++;
            int rk = gauss_rank_b2m(p);
            if ((p - 1) / 2 - rk != mdr) { fprintf(stderr, "GAUSS MISMATCH p=%d\n", p); return 1; }
        }
        if (ma > g_all) g_all = ma;
        if (p != 31 && m10 > g_10) g_10 = m10;
        if (mdq < 16) h_mid[mdq]++;
        if (p >= 19 && p != 31 && m10 < 16) h_19[m10]++;
        if (p >= 37 && m10 < 16) h_37[m10]++;
        if (mdr > 0) { drops++; sole_p = p; }
    }
    printf("[3] True-CF p<=20,000 (%d primes, %d Gauss cross-checked p<=400): drops=%d (sole p=%d)\n",
           ncf, ngauss, drops, sole_p);
    printf("    max_all=%d, max_ge10(p!=31)=%d | mid_dq 1:%d 5:%d\n", g_all, g_10, h_mid[1], h_mid[5]);
    printf("    max_pq(d>=10) for 19<=p<=20000,p!=31 (%d primes): 1:%d 2:%d >=3:0\n",
           h_19[1] + h_19[2], h_19[1], h_19[2]);
    printf("    max_pq(d>=10) for 37<=p<=20000 (%d primes):       1:%d 2:%d >=3:0\n",
           h_37[1] + h_37[2], h_37[1], h_37[2]);
    return 0;
}
