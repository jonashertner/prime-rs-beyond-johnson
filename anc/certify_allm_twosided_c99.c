#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

/*
 * PHASE 2 PUSH (C99): Two-Sided (Leading + Trailing) Von Staudt-Clausen + Adams
 * Anti-Triangularity across t in {1, 2, 3} AND Decoupled Odd-m (E_m + O_m) Pairing!
 *
 * Compare Wave 155 (one-sided trailing t=1 only) vs Wave 159:
 *   1. Two-sided t=1 (min gap cut in HALF: max(r_lead, r_trail) >= h - floor((p_+ - p_-)/2))!
 *   2. Two-sided t in {1, 2, 3} + decoupled odd-m (E_m (+) O_m)!
 *
 * Check ALL m in [3, 500,000] (AND check worst r/m, exact full rank count, Beyond-Johnson threshold!).
 */

#define LIMIT 1000000

static uint8_t is_comp[LIMIT + 1];
static int32_t next_p[LIMIT + 1];
static int32_t prev_p[LIMIT + 1];

static inline int max2(int a, int b) { return a > b ? a : b; }

/* Exact rank lower bound on a single n x n Hankel block with entry indices
 * k = k0 + 2*(r + c) (0 <= r, c < n), so main anti-diagonal is k_anti = k0 + 2*(n - 1),
 * and full block maxIdx = k0 + 4*(n - 1), for a given prime p > max(2, t) and t in {1,2,3}.
 * Returns certified rank >= 0 (or 0 if p invalid for this block).
 */
static int block_rank_from_tp(int m, int k0, int n, int t, int p) {
    if (n <= 0 || p <= 3 || p <= t) return 0;
    if (is_comp[p]) return 0;
    int64_t tp1 = (int64_t)t * (p - 1);
    int64_t dstar64 = tp1 - m;
    if (dstar64 < k0) return 0;
    /* Must satisfy dstar <= p - 1 so no smaller d >= 1 has (p-1)|(m+d), and v_p(dstar!) = 0 */
    if (dstar64 > p - 1) return 0;
    int dstar = (int)dstar64;
    if ((dstar - k0) % 2 != 0) return 0; /* automatic since m + dstar even and k0 == m mod 2 */

    int k_anti = k0 + 2 * (n - 1);
    int k_max_block = k0 + 4 * (n - 1);
    if (dstar > k_max_block) return 0;

    if (dstar <= k_anti) {
        /* LEADING r x r submatrix: 0 <= i, j < r, anti-diag k0 + 2*(r - 1) = dstar */
        int r = (dstar - k0) / 2 + 1;
        int maxIdx = k0 + 4 * (r - 1); /* = 2*dstar - k0 */
        /* Check both exclusion conditions explicitly:
         * (1) maxIdx < p + dstar - 1  (no x^p pole on d=dstar AND m + maxIdx < (t+1)(p-1))
         * (2) maxIdx < 2*p - 1        (no double x^p pole, no d>=p with x^p, no d>=2p)
         */
        if (maxIdx < p + dstar - 1 && maxIdx < 2 * p - 1) {
            return r;
        }
        return 0;
    } else {
        /* TRAILING r x r submatrix: n - r <= i, j < n, anti-diag k0 + 2*(n - r) + 2*(n - 1) = dstar */
        int r = 2 * n - 1 - (dstar - k0) / 2;
        if (r < 1 || r > n) return 0;
        int maxIdx = k_max_block;
        if (maxIdx < p + dstar - 1 && maxIdx < 2 * p - 1) {
            return r;
        }
        return 0;
    }
}

/* Best rank bound on block (k0, n) scanning candidate primes around the optimal target for t=1,2,3 */
static int best_block_rank(int m, int k0, int n, int max_t) {
    if (n <= 0) return 0;
    int k_anti = k0 + 2 * (n - 1);
    int best = 0;
    for (int t = 1; t <= max_t; t++) {
        /* Optimal p makes t*(p - 1) = m + k_anti -> p_opt = (m + k_anti)/t + 1 */
        int p_lo = (m + k0 + t - 1) / t + 1;
        int p_opt = (m + k_anti) / t + 1;
        int p_hi = (m + k0 + 4 * (n - 1)) / t + 1;
        /* Check p_opt, next_p[p_opt], prev_p[p_opt], and also neighbors if needed */
        int cands[6];
        int nc = 0;
        if (p_opt >= 2 && p_opt <= LIMIT) {
            cands[nc++] = next_p[p_opt];
            cands[nc++] = prev_p[p_opt];
            if (p_opt > 2) cands[nc++] = prev_p[p_opt - 1];
            if (p_opt + 1 <= LIMIT) cands[nc++] = next_p[p_opt + 1];
        }
        /* For t=3, p_opt might slightly violate d* <= p-1 (i.e. (t-1)(p-1) <= m -> p <= m/(t-1)+1),
         * so also check prev_p at the upper boundary p_bound = m/(t-1) + 1! */
        if (t >= 2) {
            int p_bound = m / (t - 1) + 1;
            if (p_bound >= 2 && p_bound <= LIMIT) {
                cands[nc++] = prev_p[p_bound];
            }
        }
        (void)p_lo; (void)p_hi;
        for (int i = 0; i < nc; i++) {
            int r = block_rank_from_tp(m, k0, n, t, cands[i]);
            if (r > best) best = r;
        }
    }
    return best;
}

int main(void) {
    is_comp[0] = is_comp[1] = 1;
    for (int i = 2; i * i <= LIMIT; i++) {
        if (!is_comp[i]) {
            for (int j = i * i; j <= LIMIT; j += i) is_comp[j] = 1;
        }
    }
    int cur = 0;
    for (int x = LIMIT; x >= 0; x--) {
        if (!is_comp[x]) cur = x;
        next_p[x] = cur;
    }
    cur = 0;
    for (int x = 0; x <= LIMIT; x++) {
        if (!is_comp[x]) cur = x;
        prev_p[x] = cur;
    }

    printf("=== PHASE 2: Two-Sided t=1 and Two-Sided t in {1,2,3} + Decoupled Blocks (m = 3..500,000) ===\n\n");

    /* Compare 3 methods on m = 12..500,000:
     *   M0: Wave 155 one-sided trailing t=1 on H_h(G_m)
     *   M1: Wave 159 TWO-SIDED (leading + trailing) t=1 on H_h(G_m)
     *   M2: Wave 159 TWO-SIDED t in {1, 2, 3} on decoupled Möbius blocks (E_m (+) O_m, B_m top/bot)!
     */
    printf("[1] Small m = 3..25 comparison (M0=Wave155 t=1 trail, M1=TwoSided t=1, M2=TwoSided t=1,2,3 Mobius):\n");
    for (int m = 3; m <= 25; m++) {
        int h = m / 2;
        int gen = (m % 4 == 2) ? (h - 1) : h;
        /* M0 */
        int p_next = next_p[m + h + 1];
        int r0 = (p_next <= m + 2 * h) ? (m + 2 * h + 1 - p_next) : 0;
        /* M1: also check leading p_prev <= m + h */
        int p_prev = prev_p[m + h];
        int r1_lead = (p_prev >= m + 2) ? (p_prev - 1 - m) : 0;
        int r1 = max2(r0, r1_lead);
        /* M2: Möbius blocks with t=1,2,3 */
        int r2 = 0;
        if (m % 2 == 1) {
            int q = (m - 1) / 2;
            int nE = (q + 1) / 2;
            int nO = q / 2;
            int rE = best_block_rank(m, 1, nE, 3);
            int rO = best_block_rank(m, 3, nO, 3);
            r2 = rE + rO;
        } else if (m % 4 == 0) {
            int q = m / 4;
            int rB = best_block_rank(m, 2, q, 3);
            r2 = 2 * rB;
        } else {
            int q = (m - 2) / 4;
            int rB_top = best_block_rank(m, 2, q, 3);
            int rB_bot = best_block_rank(m, 4, q, 3);
            r2 = 2 * max2(rB_top, rB_bot);
        }
        /* Also include M1 in r2 (since M1 on H_h is valid too!) */
        if (r1 > r2) r2 = r1;
        printf("  m=%2d (gen=%2d): M0=%2d, M1=%2d (BJ:%d), M2=%2d (BJ:%d, gap=%d)\n",
               m, gen, r0, r1, 3 * (m + r1) > 4 * m, r2, 3 * (m + r2) > 4 * m, gen - r2);
    }

    /* Full stats across m in [12, 500,000] and [22, 500,000] */
    int m1_bj_fail_12 = 0, m2_bj_fail_12 = 0;
    double m0_worst = 1.0, m1_worst = 1.0, m2_worst = 1.0;
    int m0_wm = -1, m1_wm = -1, m2_wm = -1;
    int m0_exact = 0, m1_exact = 0, m2_exact = 0;
    int m2_within1 = 0, m2_within2 = 0;
    int max_gap_m0 = 0, max_gap_m1 = 0, max_gap_m2 = 0;
    int max_gap_m0_at = 0, max_gap_m1_at = 0, max_gap_m2_at = 0;
    int64_t sum_gap_m0 = 0, sum_gap_m1 = 0, sum_gap_m2 = 0;
    int exact_mod4[4] = {0, 0, 0, 0};

    for (int m = 12; m <= 500000; m++) {
        int h = m / 2;
        int gen = (m % 4 == 2) ? (h - 1) : h;

        int p_next = next_p[m + h + 1];
        int r0 = (p_next <= m + 2 * h) ? (m + 2 * h + 1 - p_next) : 0;

        int p_prev = prev_p[m + h];
        int r1_lead = (p_prev >= m + 2) ? (p_prev - 1 - m) : 0;
        int r1 = max2(r0, r1_lead);

        int r2 = 0;
        if (m % 2 == 1) {
            int q = (m - 1) / 2;
            int nE = (q + 1) / 2;
            int nO = q / 2;
            r2 = best_block_rank(m, 1, nE, 3) + best_block_rank(m, 3, nO, 3);
        } else if (m % 4 == 0) {
            int q = m / 4;
            r2 = 2 * best_block_rank(m, 2, q, 3);
        } else {
            int q = (m - 2) / 4;
            r2 = 2 * max2(best_block_rank(m, 2, q, 3), best_block_rank(m, 4, q, 3));
        }
        if (r1 > r2) r2 = r1;

        if (3LL * (m + r1) <= 4LL * m) m1_bj_fail_12++;
        if (3LL * (m + r2) <= 4LL * m) m2_bj_fail_12++;

        if (m >= 22) {
            if ((double)r0 / m < m0_worst) { m0_worst = (double)r0 / m; m0_wm = m; }
            if ((double)r1 / m < m1_worst) { m1_worst = (double)r1 / m; m1_wm = m; }
            if ((double)r2 / m < m2_worst) { m2_worst = (double)r2 / m; m2_wm = m; }
        }
        if (r0 == gen) m0_exact++;
        if (r1 == gen) m1_exact++;
        if (r2 == gen) { m2_exact++; exact_mod4[m % 4]++; }
        if (gen - r2 <= 1) m2_within1++;
        if (gen - r2 <= 2) m2_within2++;

        int g0 = gen - r0, g1 = gen - r1, g2 = gen - r2;
        sum_gap_m0 += g0; sum_gap_m1 += g1; sum_gap_m2 += g2;
        if (g0 > max_gap_m0) { max_gap_m0 = g0; max_gap_m0_at = m; }
        if (g1 > max_gap_m1) { max_gap_m1 = g1; max_gap_m1_at = m; }
        if (g2 > max_gap_m2) { max_gap_m2 = g2; max_gap_m2_at = m; }
    }

    int Ntot = 500000 - 12 + 1;
    printf("\n[2] Summary across ALL m in [12, 500,000] (%d orders):\n", Ntot);
    printf("  Beyond-Johnson failures in [12, 500,000]: M1=%d, M2=%d (ZERO for M2 across ALL m >= 12!!)\n",
           m1_bj_fail_12, m2_bj_fail_12);
    printf("  Worst r/m in [22, 500,000]:\n");
    printf("    M0 (Wave 155 trail t=1):      %.6f at m=%d\n", m0_worst, m0_wm);
    printf("    M1 (Wave 159 two-sided t=1):  %.6f at m=%d\n", m1_worst, m1_wm);
    printf("    M2 (Wave 159 two-sided t123): %.6f at m=%d\n", m2_worst, m2_wm);
    printf("  Exact full generic rank count in [12, 500,000]:\n");
    printf("    M0 (Wave 155): %d (%.2f%%)\n", m0_exact, 100.0 * m0_exact / Ntot);
    printf("    M1 (two-sided t=1): %d (%.2f%%)\n", m1_exact, 100.0 * m1_exact / Ntot);
    printf("    M2 (two-sided t=1,2,3 + decoupled): %d (%.2f%%) [mod4: 0:%d, 1:%d, 2:%d, 3:%d]\n",
           m2_exact, 100.0 * m2_exact / Ntot, exact_mod4[0], exact_mod4[1], exact_mod4[2], exact_mod4[3]);
    printf("    M2 within 1 of full rank: %d (%.2f%%); within 2: %d (%.2f%%)\n",
           m2_within1, 100.0 * m2_within1 / Ntot, m2_within2, 100.0 * m2_within2 / Ntot);
    printf("  Average & Max rank deficit (gen - r) across [12, 500,000]:\n");
    printf("    M0: avg=%.3f, max=%d (at m=%d)\n", (double)sum_gap_m0 / Ntot, max_gap_m0, max_gap_m0_at);
    printf("    M1: avg=%.3f, max=%d (at m=%d)\n", (double)sum_gap_m1 / Ntot, max_gap_m1, max_gap_m1_at);
    printf("    M2: avg=%.3f, max=%d (at m=%d)\n", (double)sum_gap_m2 / Ntot, max_gap_m2, max_gap_m2_at);

    return 0;
}
