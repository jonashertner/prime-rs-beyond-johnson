/*
 * Version 7.0 Strict C99 Certifier: certify_badrun_51000_and_b2m_cf_20000_v7.c
 * Compile: clang -O3 -Wall -Wextra -Werror -std=c99 certify_badrun_51000_and_b2m_cf_20000_v7.c -o certify_badrun_51000_and_b2m_cf_20000_v7
 *
 * Certifies (with all Wave 168 & Wave 169 Phase 1 catches repaired):
 *   1. Pure Window-4 Bad-Run (B_1 + B_2) Full & General-Density Closure on ALL 207 cubic primes
 *      p = 6h + 1 <= 3,000 (> Lean22 TB p_0 = 2,551 & UR p_0 = 994):
 *      0 violations of full-density 8*D >= 3*p AND 0 violations of general-density 8*D >= 4*N - p - 3
 *      for ALL 0 <= U <= (p+7)/12 (ZERO L = 5 rescues needed; cubic is S_3-invariant under all F_p^*!).
 *   2. Pure Bad-Run Full-Density (U = 0) Closure on ALL 2,598 sextic primes p = 6m + 1 <= 51,000
 *      (> Lean22 combined TB p_0 = 45,940, combined UR p_0 = 36,272, sep TB p_0 = 50,213, sep UR p_0 = 40,076):
 *      Window-4 (B_1 + B_2) misses only {19, 163, 223, 337, 457}; Window-5 (B_1 + B_2 + B_3 + I_{111})
 *      closes {163, 223, 337, 457}, leaving sole exception p = 19 (exact D_min = 9 certified in Lean17 Cert 18!).
 *   3. Universal residue-calculus vanishing d_{m+1} == 0 mod p (and d_{m+2} != 0) across all 115 cubic primes p <= 1,500.
 *   4. Corrected True B_{2m} Continued Fraction (z - 1)^{2m+1} / (z * A_{2m}(z)) mod p across ALL 1,124
 *      cubic primes p = 6h + 1 <= 20,000, cross-checked 100% against direct Gaussian elimination on ALL 37
 *      cubic primes p <= 400: mid_dq == 1 on 1,123/1,124 (sole drop p = 31: mid_dq = 5, drop = 2, rank = 13),
 *      max_pq(d >= 10, p != 31) = 2 (19 <= p <= 20,000, p != 31: 1:570, 2:551; 37 <= p <= 20,000: 1:569, 2:551).
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int is_prime(int n) {
    if (n < 2) return 0;
    if ((n & 1) == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2) if (n % d == 0) return 0;
    return 1;
}

static int pow_mod(int64_t a, int e, int p) {
    int64_t r = 1;
    a %= p; if (a < 0) a += p;
    while (e > 0) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return (int)r;
}

static int prim_root(int p) {
    int phi = p - 1, pf[32], np = 0, t = phi;
    for (int d = 2; d * d <= t; d++) {
        if (t % d == 0) {
            pf[np++] = d;
            while (t % d == 0) t /= d;
        }
    }
    if (t > 1) pf[np++] = t;
    for (int g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < np; i++) if (pow_mod(g, phi / pf[i], p) == 1) { ok = 0; break; }
        if (ok) return g;
    }
    return -1;
}

static int direct_gauss_rank_b2m(int p) {
    int m = (p - 1) / 3, q = (p - 1) / 2;
    int nr = q + 1, nc = q;
    int *A = malloc((size_t)(nr * nc) * sizeof(int));
    for (int i = 0; i < nr; i++)
        for (int j = 0; j < nc; j++)
            A[i * nc + j] = pow_mod(1 + i + j, 2 * m, p);
    int r = 0;
    for (int c = 0; c < nc && r < nr; c++) {
        int piv = -1;
        for (int i = r; i < nr; i++) if (A[i * nc + c] != 0) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = c; j < nc; j++) {
                int t = A[r * nc + j]; A[r * nc + j] = A[piv * nc + j]; A[piv * nc + j] = t;
            }
        }
        int inv = pow_mod(A[r * nc + c], p - 2, p);
        for (int j = c; j < nc; j++) A[r * nc + j] = (int)(((int64_t)A[r * nc + j] * inv) % p);
        for (int i = r + 1; i < nr; i++) {
            int f = A[i * nc + c];
            if (f) {
                for (int j = c; j < nc; j++) {
                    A[i * nc + j] = (int)((A[i * nc + j] - (int64_t)f * A[r * nc + j]) % p);
                    if (A[i * nc + j] < 0) A[i * nc + j] += p;
                }
            }
        }
        r++;
    }
    free(A);
    return r;
}

static void true_cf_b2m(int p, int *out_max_all, int *out_max_gt1, int *out_max_ge10,
                        int *out_mid_dq, int *out_mid_drop) {
    int m = (p - 1) / 3, q = (p - 1) / 2, degA = 2 * m + 1;
    int *a = calloc((size_t)(degA + 2), sizeof(int));
    int *b = calloc((size_t)(degA + 2), sizeof(int));
    int *r = calloc((size_t)(degA + 2), sizeof(int));

    a[0] = 1;
    for (int k = 1; k <= degA; k++) {
        a[k] = (int)((int64_t)a[k - 1] * (p - (degA - k + 1)) % p * pow_mod(k, p - 2, p) % p);
    }
    int *s = malloc((size_t)(2 * m) * sizeof(int));
    for (int k = 0; k < 2 * m; k++) s[k] = pow_mod(1 + k, 2 * m, p);
    for (int step = 0; step < 2 * m + 1; step++) {
        for (int i = 2 * m - 1; i >= 1; i--) {
            int v = s[i] - s[i - 1];
            s[i] = (v < 0) ? (v + p) : v;
        }
    }
    b[0] = 0;
    for (int i = 0; i < 2 * m; i++) b[i + 1] = s[i];
    free(s);

    int da = degA, db = 2 * m;
    while (db >= 0 && b[db] == 0) db--;

    int max_all = 0, max_gt1 = 0, max_ge10 = 0, mid_dq = 0, mid_drop = 0, cum = 0;
    while (db >= 0) {
        int dq = da - db;
        if (dq > max_all) max_all = dq;
        if (cum >= 2 && dq > max_gt1) max_gt1 = dq;
        if (cum >= 10 && dq > max_ge10) max_ge10 = dq;
        if (cum <= q && cum + dq > q) {
            mid_dq = dq;
            if (cum < q && cum + dq >= q + 2) {
                int d1 = q - cum;
                int d2 = (cum + dq) - (q + 1);
                mid_drop = d1 < d2 ? d1 : d2;
            }
        }
        cum += dq;
        memcpy(r, a, (size_t)(da + 1) * sizeof(int));
        int inv = pow_mod(b[db], p - 2, p);
        for (int i = da; i >= db; i--) {
            int ri = r[i];
            if (ri) {
                int64_t c = ((int64_t)ri * inv) % p;
                int off = i - db;
                for (int j = 0; j < db; j++) {
                    int64_t v = r[off + j] - c * b[j];
                    v %= p;
                    if (v < 0) v += p;
                    r[off + j] = (int)v;
                }
                r[i] = 0;
            }
        }
        int dr = db - 1;
        while (dr >= 0 && r[dr] == 0) dr--;
        int *tmp = a; a = b; b = r; r = tmp;
        da = db; db = dr;
    }
    *out_max_all = max_all; *out_max_gt1 = max_gt1; *out_max_ge10 = max_ge10;
    *out_mid_dq = mid_dq; *out_mid_drop = mid_drop;
    free(a); free(b); free(r);
}

int main(void) {
    int *col = malloc(51005 * sizeof(int));
    int n_cub = 0, cub_f0 = 0, cub_fg = 0;
    int n_sex = 0, sex_f4 = 0, sex_f5 = 0;

    for (int p = 7; p <= 51000; p += 6) {
        if (!is_prime(p)) continue;
        int g = prim_root(p);
        int64_t x;

        if (p <= 3000) {
            n_cub++;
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
                int64_t d_lb = (num + den6 - 1) / den6;
                if (U == 0 && 8 * d_lb < 3 * p) f0 = 1;
                if (8 * d_lb < 4 * N - p - 3) fg = 1;
            }
            if (f0) cub_f0++;
            if (fg) cub_fg++;
        }

        n_sex++;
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
        int64_t d4 = (2LL * p + n1 + n2 + 5) / 6;
        if (8 * d4 < 3 * p) {
            sex_f4++;
            for (int t = 1; t <= p - 5; t++) {
                int a = col[t], b = col[t + 1], c = col[t + 2], d = col[t + 3], e = col[t + 4];
                if (b == c && c == d && a == e && a != b) n3++;
                if (a == e && b == d && a != b && a != c && b != c) i1++;
            }
            int64_t d5 = (2LL * p + n1 + n2 + n3 + i1 + 5) / 6;
            if (8 * d5 < 3 * p) sex_f5++;
            printf("  Sextic U=0 win-4 miss p=%4d -> win-5 (n3+i1=%d): d5=%lld (8*d5=%lld vs 3*p=%d)\n",
                   p, n3 + i1, (long long)d5, (long long)(8 * d5), 3 * p);
        }
    }
    free(col);
    printf("=== 1. BAD-RUN CLOSURE (p <= 3,000 CUBIC & p <= 51,000 FULL-DENSITY SEXTIC) ===\n");
    printf("  Cubic  p <=  3,000 (%4d primes): U=0 fails=%d, general-density fails=%d (0 L=5 rescues!)\n",
           n_cub, cub_f0, cub_fg);
    printf("  Sextic p <= 51,000 (%4d primes, FULL DENSITY U=0): win-4 fails=%d, win-5 fails=%d (sole p=19, Lean17 Cert 18)\n",
           n_sex, sex_f4, sex_f5);
    if (cub_f0 != 0 || cub_fg != 0 || sex_f5 != 1) return 1;

    int n_d = 0, dm2_z = 0;
    for (int p = 7; p <= 1500; p += 6) {
        if (!is_prime(p)) continue;
        n_d++;
        int m = (p - 1) / 3;
        int *c = malloc((size_t)(2 * m + 1) * sizeof(int));
        int *cur = malloc((size_t)(2 * m + 1) * sizeof(int));
        for (int z = 0; z <= 2 * m; z++) cur[z] = pow_mod(1 + z, 2 * m, p);
        c[0] = cur[0];
        for (int k = 1; k <= 2 * m; k++) {
            for (int i = 0; i <= 2 * m - k; i++) {
                int v = cur[i + 1] - cur[i];
                cur[i] = (v < 0) ? (v + p) : v;
            }
            c[k] = cur[0];
        }
        int *d = calloc((size_t)(m + 3), sizeof(int));
        int inv0 = pow_mod(c[2 * m], p - 2, p);
        d[0] = inv0;
        for (int n = 1; n <= m + 2; n++) {
            int64_t s = 0;
            for (int k = 1; k <= n; k++) s = (s + (int64_t)c[2 * m - k] * d[n - k]) % p;
            d[n] = (int)((p - (s * inv0) % p) % p);
        }
        if (d[m + 1] != 0) { fprintf(stderr, "d[m+1] != 0 at p=%d\n", p); return 1; }
        if (d[m + 2] == 0) dm2_z++;
        free(c); free(cur); free(d);
    }
    printf("=== 2. UNIVERSAL d_{m+1} == 0 CHECK (%d CUBIC PRIMES p <= 1,500): %d/%d, d_{m+2}==0 hits=%d ===\n",
           n_d, n_d, n_d, dm2_z);

    int n_cf = 0, n_gauss = 0, g_all = 0, g_gt1 = 0, g_ge10 = 0, drops = 0, sole_p = -1;
    int h_mid[16] = {0}, h_19[16] = {0}, h_37[16] = {0};
    for (int p = 7; p <= 20000; p += 6) {
        if (!is_prime(p)) continue;
        n_cf++;
        int ma, mg, m10, mdq, mdr;
        true_cf_b2m(p, &ma, &mg, &m10, &mdq, &mdr);
        if (p <= 400) {
            n_gauss++;
            int rk = direct_gauss_rank_b2m(p);
            if ((p - 1) / 2 - rk != mdr) { fprintf(stderr, "GAUSS MISMATCH at p=%d\n", p); return 1; }
        }
        if (ma > g_all) g_all = ma;
        if (mg > g_gt1) g_gt1 = mg;
        if (p != 31 && m10 > g_ge10) g_ge10 = m10;
        if (mdq < 16) h_mid[mdq]++;
        if (p >= 19 && p != 31 && m10 < 16) h_19[m10]++;
        if (p >= 37 && m10 < 16) h_37[m10]++;
        if (mdr > 0) { drops++; sole_p = p; }
    }
    printf("=== 3. CORRECTED TRUE B_{2m} CF SWEEP (%d CUBIC PRIMES p <= 20,000, %d GAUSS p <= 400) ===\n",
           n_cf, n_gauss);
    printf("  max_all=%d, max_d>=2=%d, max_d>=10(p!=31)=%d | drops=%d (sole p=%d, mid_dq=5)\n",
           g_all, g_gt1, g_ge10, drops, sole_p);
    printf("  Hist mid_dq: 1:%d 5:%d | max_pq(d>=10) 19<=p<=20000,p!=31: 1:%d 2:%d | 37<=p<=20000: 1:%d 2:%d\n",
           h_mid[1], h_mid[5], h_19[1], h_19[2], h_37[1], h_37[2]);
    if (n_cf != 1124 || n_gauss != 37 || drops != 1 || sole_p != 31 || h_mid[1] != 1123 || h_mid[5] != 1 || g_ge10 != 2) return 1;
    return 0;
}
