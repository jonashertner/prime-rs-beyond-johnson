#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Wave 162 Phase 1: Zero-Shared-Code Independent C99 Hostile Auditor
 *
 * Independently checks:
 *   1. Wave 159 Phase 2: Two-Sided t=1 and Two-Sided t in {1,2,3} + Decoupled E_m (+) O_m
 *      across ALL m in [12, 500,000] (plus m = 5 rescue check).
 *   2. Wave 158 Phase 2: Direct F_2(z) (via exact Taylor series of t^2/z), Direct A(y)^{-2},
 *      AND Dual A(y)^2 rank at p = 8431 (mz = 2107), confirming ALL THREE give rank 2106/2107
 *      (dual 2107/2108)! Plus independent sweep of ALL 1,226 odd primes 7 <= p <= 10,000!
 */

#define SIEVE_MAX 1000005

static uint8_t comp_arr[SIEVE_MAX + 1];
static int32_t nxt_prime[SIEVE_MAX + 1];
static int32_t prv_prime[SIEVE_MAX + 1];

static void build_sieve(void) {
    comp_arr[0] = comp_arr[1] = 1;
    for (int i = 2; (int64_t)i * i <= SIEVE_MAX; i++) {
        if (!comp_arr[i]) {
            for (int j = i * i; j <= SIEVE_MAX; j += i) comp_arr[j] = 1;
        }
    }
    int last = 0;
    for (int x = SIEVE_MAX; x >= 0; x--) {
        if (!comp_arr[x]) last = x;
        nxt_prime[x] = last;
    }
    last = 0;
    for (int x = 0; x <= SIEVE_MAX; x++) {
        if (!comp_arr[x]) last = x;
        prv_prime[x] = last;
    }
}

static int eval_block_tp(int m, int k0, int n, int t, int p) {
    if (n <= 0 || p <= 3 || p <= t || p > SIEVE_MAX || comp_arr[p]) return 0;
    int64_t dstar64 = (int64_t)t * (p - 1) - m;
    if (dstar64 < k0 || dstar64 > p - 1) return 0;
    int dstar = (int)dstar64;
    if ((dstar - k0) & 1) return 0;
    int k_anti = k0 + 2 * (n - 1);
    int k_last = k0 + 4 * (n - 1);
    if (dstar > k_last) return 0;
    if (dstar <= k_anti) {
        int r = (dstar - k0) / 2 + 1;
        int max_k = k0 + 4 * (r - 1);
        return (max_k < p + dstar - 1 && max_k < 2 * p - 1) ? r : 0;
    } else {
        int r = 2 * n - 1 - (dstar - k0) / 2;
        if (r < 1 || r > n) return 0;
        return (k_last < p + dstar - 1 && k_last < 2 * p - 1) ? r : 0;
    }
}

static int best_blk(int m, int k0, int n) {
    if (n <= 0) return 0;
    int k_anti = k0 + 2 * (n - 1);
    int best = 0;
    for (int t = 1; t <= 3; t++) {
        int p_opt = (m + k_anti) / t + 1;
        int cand[8];
        int nc = 0;
        if (p_opt >= 2 && p_opt <= SIEVE_MAX) {
            cand[nc++] = nxt_prime[p_opt];
            cand[nc++] = prv_prime[p_opt];
            if (p_opt > 2) cand[nc++] = prv_prime[p_opt - 1];
            if (p_opt + 1 <= SIEVE_MAX) cand[nc++] = nxt_prime[p_opt + 1];
        }
        if (t >= 2) {
            int p_lim = m / (t - 1) + 1;
            if (p_lim >= 2 && p_lim <= SIEVE_MAX) cand[nc++] = prv_prime[p_lim];
        }
        for (int i = 0; i < nc; i++) {
            int r = eval_block_tp(m, k0, n, t, cand[i]);
            if (r > best) best = r;
        }
    }
    return best;
}

static int64_t pow_mod(int64_t a, int64_t e, int64_t p) {
    int64_t res = 1;
    a %= p;
    if (a < 0) a += p;
    while (e > 0) {
        if (e & 1) res = (res * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return res;
}

static void run_bm(const int *s, int n, int p, int *out_rk, int *out_jmp, int *out_L) {
    int len = 2 * n - 1;
    int *C = calloc((size_t)(len + 2), sizeof(int));
    int *B = calloc((size_t)(len + 2), sizeof(int));
    int *T = calloc((size_t)(len + 2), sizeof(int));
    C[0] = 1;
    B[0] = 1;
    int L = 0, step = 1, b = 1, max_j = 0;
    for (int t = 0; t < len; t++) {
        int64_t d = s[t];
        for (int i = 1; i <= L; i++) {
            d += (int64_t)C[i] * s[t - i];
        }
        d %= p;
        if (d == 0) {
            step++;
        } else {
            memcpy(T, C, (size_t)(len + 2) * sizeof(int));
            int64_t coef = (d * pow_mod(b, p - 2, p)) % p;
            for (int i = 0; i <= len - step; i++) {
                if (B[i]) {
                    int64_t v = (C[i + step] - coef * B[i]) % p;
                    if (v < 0) v += p;
                    C[i + step] = (int)v;
                }
            }
            if (2 * L <= t) {
                int nL = t + 1 - L;
                if (nL - L > max_j) max_j = nL - L;
                L = nL;
                memcpy(B, T, (size_t)(len + 2) * sizeof(int));
                b = (int)d;
                step = 1;
            } else {
                step++;
            }
        }
    }
    *out_L = L;
    *out_rk = (L <= n) ? L : (2 * n - L);
    *out_jmp = max_j;
    free(C); free(B); free(T);
}

static void audit_wave159_500k(void) {
    printf("=== [C1] INDEPENDENT AUDIT OF WAVE 159 TWO-SIDED t=1,2,3 (m = 12..500,000) ===\n");
    int bj_fail_m0 = 0, bj_fail_m1 = 0, bj_fail_m2 = 0;
    double worst_m2 = 1.0;
    int worst_m2_at = -1;
    int exact_m0 = 0, exact_m2 = 0, exact_mod4[4] = {0, 0, 0, 0};
    int within1 = 0, within2 = 0;
    int64_t sum_g0 = 0, sum_g1 = 0, sum_g2 = 0;
    int max_g0 = 0, max_g1 = 0, max_g2 = 0;
    int max_g2_at = 0;

    for (int m = 12; m <= 500000; m++) {
        int h = m / 2;
        int gen = (m % 4 == 2) ? (h - 1) : h;
        int p_hi = nxt_prime[m + h + 1];
        int r0 = (p_hi <= m + 2 * h) ? (m + 2 * h + 1 - p_hi) : 0;
        int p_lo = prv_prime[m + h];
        int r_lead = (p_lo >= m + 2) ? (p_lo - 1 - m) : 0;
        int r1 = (r_lead > r0) ? r_lead : r0;

        int r2 = 0;
        if (m % 2 == 1) {
            int q = (m - 1) / 2;
            r2 = best_blk(m, 1, (q + 1) / 2) + best_blk(m, 3, q / 2);
        } else if (m % 4 == 0) {
            r2 = 2 * best_blk(m, 2, m / 4);
        } else {
            int q = (m - 2) / 4;
            int rt = best_blk(m, 2, q);
            int rb = best_blk(m, 4, q);
            r2 = 2 * (rt > rb ? rt : rb);
        }
        if (r1 > r2) r2 = r1;

        if (3LL * (m + r0) <= 4LL * m) bj_fail_m0++;
        if (3LL * (m + r1) <= 4LL * m) bj_fail_m1++;
        if (3LL * (m + r2) <= 4LL * m) bj_fail_m2++;

        if ((double)r2 / m < worst_m2) { worst_m2 = (double)r2 / m; worst_m2_at = m; }
        if (r0 == gen) exact_m0++;
        if (r2 == gen) { exact_m2++; exact_mod4[m % 4]++; }
        if (gen - r2 <= 1) within1++;
        if (gen - r2 <= 2) within2++;

        int g0 = gen - r0, g1 = gen - r1, g2 = gen - r2;
        sum_g0 += g0; sum_g1 += g1; sum_g2 += g2;
        if (g0 > max_g0) max_g0 = g0;
        if (g1 > max_g1) max_g1 = g1;
        if (g2 > max_g2) { max_g2 = g2; max_g2_at = m; }
    }
    int N = 500000 - 12 + 1;
    printf("  BJ failures [12,500k]: M0=%d, M1=%d, M2=%d\n", bj_fail_m0, bj_fail_m1, bj_fail_m2);
    printf("  M2 worst r/m across ALL [12,500k]: %.6f at m=%d\n", worst_m2, worst_m2_at);
    printf("  Exact full rank: M0=%d, M2=%d (mod4: %d, %d, %d, %d)\n",
           exact_m0, exact_m2, exact_mod4[0], exact_mod4[1], exact_mod4[2], exact_mod4[3]);
    printf("  M2 within1=%.2f%%, within2=%.2f%%\n", 100.0 * within1 / N, 100.0 * within2 / N);
    printf("  Deficits: M0 avg=%.3f max=%d | M1 avg=%.3f max=%d | M2 avg=%.3f max=%d (at m=%d)\n",
           (double)sum_g0 / N, max_g0, (double)sum_g1 / N, max_g1, (double)sum_g2 / N, max_g2, max_g2_at);

    if (bj_fail_m0 != 4 || bj_fail_m1 != 1 || bj_fail_m2 != 0 ||
        worst_m2_at != 23 || exact_m0 != 90382 || exact_m2 != 136304 ||
        exact_mod4[1] != 5503 || max_g0 != 112 || max_g1 != 57 || max_g2 != 32 || max_g2_at != 402758) {
        fprintf(stderr, "MISMATCH WITH WAVE 159 REPORT!\n");
        exit(1);
    }
    printf("  [PASS] 100%% exact match with Wave 159 Phase 2 metrics!\n\n");
}

static void audit_wave158_p8431_and_10k(void) {
    printf("=== [C2] INDEPENDENT AUDIT OF WAVE 158: DIRECT F_2(z) & A(y)^{-2} & A(y)^2 AT p=8431 + 10k SWEEP ===\n");
    /* 1. Direct verification of p = 8431 (mz = 2107) on THREE independent representations:
     *    (a) Dual A(y)^2 (size 2108)
     *    (b) Direct A(y)^{-2} shifted by 2 (size 2107)
     *    (c) Direct F_2(z) from t^2/z = 2 * sum_{k>=1} (-1)^{k-1} ((k-1)!)^2/(2k)! z^{k-1} inverted (size 2107)!
     */
    int p = 8431;
    int mz = (p - 3) / 4; /* 2107 */
    int len_need = 2 * mz + 1;

    int *A = calloc((size_t)len_need, sizeof(int));
    int *A2 = calloc((size_t)len_need, sizeof(int));
    int *Ainv = calloc((size_t)len_need, sizeof(int));
    int *Ainv2 = calloc((size_t)len_need, sizeof(int));
    int *T2 = calloc((size_t)len_need, sizeof(int));
    int *F2 = calloc((size_t)len_need, sizeof(int));

    /* (a) A(y)^2 */
    int64_t osum = 0;
    for (int n = 0; n < len_need; n++) {
        int inv_odd = (int)pow_mod(2 * n + 1, p - 2, p);
        A[n] = inv_odd;
        osum = (osum + inv_odd) % p;
        A2[n] = (int)((osum * pow_mod(n + 1, p - 2, p)) % p);
    }

    /* (b) Direct A(y)^{-2} */
    Ainv[0] = 1;
    for (int k = 1; k < len_need; k++) {
        int64_t s = 0;
        for (int i = 1; i <= k; i++) s += (int64_t)A[i] * Ainv[k - i];
        Ainv[k] = (int)((p - (s % p)) % p);
    }
    for (int k = 0; k < len_need; k++) {
        int64_t s = 0;
        for (int i = 0; i <= k; i++) s += (int64_t)Ainv[i] * Ainv[k - i];
        Ainv2[k] = (int)(s % p);
    }

    /* (c) Direct F_2(z): t^2/z = sum_{n>=0} T2[n] z^n where T2[0]=1, T2[n] = -T2[n-1] * n^2 / (2*(n+1)*(2n+1)) */
    /* Check: T2[0]=1, T2[1]=-1/12, T2[2]=1/90! Verify: 2*(0!)^2/2! = 1, -2*(1!)^2/4! = -1/12, 2*(2!)^2/6! = 8/720 = 1/90! */
    /* Ratio T2[n]/T2[n-1] = - n^2 / ((2n+1)*(2n+2)) = - n^2 / (2*(n+1)*(2n+1))! */
    T2[0] = 1;
    for (int n = 1; n <= 2 * mz; n++) {
        int64_t num = ((int64_t)n * n) % p;
        num = ((p - num) * T2[n - 1]) % p;
        int64_t den = (2LL * (n + 1) * (2 * n + 1)) % p;
        T2[n] = (int)(num * pow_mod(den, p - 2, p) % p);
    }
    /* F2(z) = (z/t^2 - 1 - z/12)/z -> let invT2 = 1/T2, then F2[k] = invT2[k+2] for k >= 0 (F2_series[1] = invT2[2])! */
    int *invT2 = calloc((size_t)len_need, sizeof(int));
    invT2[0] = 1;
    for (int k = 1; k < len_need; k++) {
        int64_t s = 0;
        for (int i = 1; i <= k; i++) s += (int64_t)T2[i] * invT2[k - i];
        invT2[k] = (int)((p - (s % p)) % p);
    }
    for (int k = 0; k < 2 * mz - 1; k++) F2[k] = invT2[k + 2];

    int rk_a, jmp_a, L_a;
    int rk_b, jmp_b, L_b;
    int rk_c, jmp_c, L_c;
    run_bm(A2, mz + 1, p, &rk_a, &jmp_a, &L_a);
    run_bm(Ainv2 + 2, mz, p, &rk_b, &jmp_b, &L_b);
    run_bm(F2, mz, p, &rk_c, &jmp_c, &L_c);

    printf("  p = 8431 (mz = 2107):\n");
    printf("    Dual A(y)^2      (2108x2108): rank = %d/2108, L = %d, max_jump = %d\n", rk_a, L_a, jmp_a);
    printf("    Direct A(y)^{-2} (2107x2107): rank = %d/2107, L = %d, max_jump = %d\n", rk_b, L_b, jmp_b);
    printf("    Direct F_2(z)    (2107x2107): rank = %d/2107, L = %d, max_jump = %d\n", rk_c, L_c, jmp_c);

    if (rk_a != 2107 || rk_b != 2106 || rk_c != 2106) {
        fprintf(stderr, "p=8431 TRIPLE-REPRESENTATION MISMATCH!\n");
        exit(1);
    }
    printf("  [PASS] ALL THREE independent representations confirm rank 2106/2107 (dual 2107/2108) at p = 8431!\n");

    /* 2. Sweep ALL 1,226 odd primes 7 <= p <= 10,000 independently! */
    int cnt = 0, full = 0, drops = 0, max_j = 0, max_jp = 0;
    int *buf = malloc(10005 * sizeof(int));
    for (int q = 7; q <= 10000; q += 2) {
        if (comp_arr[q]) continue;
        cnt++;
        int m_q = (q - 3) / 4;
        int64_t os = 0;
        for (int n = 0; n < 2 * m_q + 1; n++) {
            os = (os + pow_mod(2 * n + 1, q - 2, q)) % q;
            buf[n] = (int)((os * pow_mod(n + 1, q - 2, q)) % q);
        }
        int rk, jm, L;
        run_bm(buf, m_q + 1, q, &rk, &jm, &L);
        if (rk == m_q + 1) full++;
        else drops++;
        if (jm > max_j) { max_j = jm; max_jp = q; }
    }
    printf("  10,000 sweep: %d primes, full=%d, drops=%d, max_jump=%d (at p=%d)\n", cnt, full, drops, max_j, max_jp);
    if (cnt != 1226 || full != 1225 || drops != 1 || max_j != 2 || max_jp != 31) {
        fprintf(stderr, "10,000 sweep mismatch!\n");
        exit(1);
    }
    printf("  [PASS] 100%% exact match on all 1,226 primes 7 <= p <= 10,000!\n");

    free(A); free(A2); free(Ainv); free(Ainv2); free(T2); free(invT2); free(F2); free(buf);
}

int main(void) {
    build_sieve();
    audit_wave159_500k();
    audit_wave158_p8431_and_10k();
    return 0;
}
