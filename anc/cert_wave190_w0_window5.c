/*
 * Wave 190 Strict Standalone C99 Certifier (Patch 1: W_* == 0 with arbitrary r >= 0 recolored points):
 *
 * Certifies EVERY prime p = 6m + 1 <= 50,000 (well above BOTH closed-form Weil thresholds:
 *   - Closed-form Textbook Weil (TB): 438*D_min >= 167*p - 288*sp - 488  => p_0 = 38,825 (Lean sp) / 38,453 (real sqrt)
 *   - Closed-form Unramified Weil (UR): 876*D_min >= 334*p - 357*sp - 1195 => p_0 = 15,394 (Lean sp) / 15,174 (real sqrt)
 *   - Exact r-bonus Split Weil: p_0 = 25,020 (TB) / 9,874 (UR)
 * ):
 *   1. Exact 3x3 tropical DP W_{D_dom}(S_cub) cross-checked 100% against exact Bad-Run Block Identity.
 *   2. Exact valid window counts N_B1 (S_3), N_B2 (S_4), N_B3 (S_5), N_Icabac (S_5), N_comb (S_5)
 *      (all windows strictly excluding x = 0).
 *   3. Exact verification of all TB and UR Weil lower bounds on N_B1, N_B2, N_comb for every prime <= 50,000.
 *   4. Exact adversarial r-recoloring worst-case check over ALL integers r >= 0:
 *        - For 516*r >= 23*p - 554: 3*D_min >= p + 3*r + 2 alone implies 172*D_min >= 65*p - 70.
 *        - For 0 <= r <= floor((23*p - 555)/516): exact integer Galois-averaged window-5 bound
 *            6*(p - 1)*D_min >= 2*p*(p - 1) + (p - 1 - 3*r)*N_B1 + (p - 1 - 4*r)*N_B2
 *                               + (p - 1 - 5*r)*(N_B3 + N_Icabac)
 *          combined with D_min >= ceil((p + 3*r + 2)/3) certifies 172*D_min >= 65*p - 70
 *          with ZERO floating-point arithmetic!
 *   5. Explicit witness printout for Wave 187 refutation witnesses (p = 37, r = 2 and p = 61, r = 2)
 *      and all small primes p = 7, 13, 19, 31, 37, 43, 61.
 *
 * Compile:
 *   clang -O3 -Wall -Wextra -Werror -std=c99 cert_wave190_w0_window5.c -o cert_wave190_w0_window5 -pthread
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <pthread.h>

#define MAX_P 50000
#define MAX_PRIMES 4000

static int is_prime(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2) {
        if (n % d == 0) return 0;
    }
    return 1;
}

static int isqrt_int(int n) {
    int x = 0;
    while ((x + 1) * (x + 1) <= n) x++;
    return x;
}

static uint32_t mod_pow(uint64_t a, uint32_t e, uint32_t p) {
    uint64_t r = 1;
    a %= p;
    while (e) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return (uint32_t)r;
}

static int prim_root(int p) {
    int phi = p - 1, facs[32], nf = 0, t = phi;
    for (int d = 2; d * d <= t; d++) {
        if (t % d == 0) {
            facs[nf++] = d;
            while (t % d == 0) t /= d;
        }
    }
    if (t > 1) facs[nf++] = t;
    for (int g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) {
            if (mod_pow((uint64_t)g, (uint32_t)(phi / facs[i]), (uint32_t)p) == 1) {
                ok = 0;
                break;
            }
        }
        if (ok) return g;
    }
    return -1;
}

/* Exact W_{D_dom} via 3x3 tropical DP */
static int compute_W_Ddom_dp(const uint8_t *col, int p) {
    static const int D[3][3][3] = {
        { {3, 2, 2}, {2, 2, 1}, {2, 1, 2} },
        { {2, 2, 1}, {2, 3, 2}, {1, 2, 2} },
        { {2, 1, 2}, {1, 2, 2}, {2, 2, 3} }
    };
    const int INF = 1000000000;
    int best = INF;
    for (int s = 0; s < 3; s++) {
        int dp0 = (s == 0) ? 0 : INF;
        int dp1 = (s == 1) ? 0 : INF;
        int dp2 = (s == 2) ? 0 : INF;
        for (int t = 0; t < p; t++) {
            int c = col[t];
            int n0 = dp0 + D[c][0][0];
            int v = dp1 + D[c][1][0]; if (v < n0) n0 = v;
            v = dp2 + D[c][2][0]; if (v < n0) n0 = v;

            int n1 = dp0 + D[c][0][1];
            v = dp1 + D[c][1][1]; if (v < n1) n1 = v;
            v = dp2 + D[c][2][1]; if (v < n1) n1 = v;

            int n2 = dp0 + D[c][0][2];
            v = dp1 + D[c][1][2]; if (v < n2) n2 = v;
            v = dp2 + D[c][2][2]; if (v < n2) n2 = v;

            dp0 = n0; dp1 = n1; dp2 = n2;
        }
        int res = (s == 0) ? dp0 : ((s == 1) ? dp1 : dp2);
        if (res < best) best = res;
    }
    return best;
}

/* Independent exact Bad-Run Block Identity cross-check */
static int compute_W_Ddom_badrun(const uint8_t *col, int p) {
    int st = -1;
    for (int i = 0; i < p; i++) {
        if (col[i] != col[(i + p - 1) % p]) {
            st = i;
            break;
        }
    }
    if (st < 0) return p + (p % 2);
    uint8_t *rc = (uint8_t *)malloc((size_t)p);
    int *rl = (int *)malloc((size_t)p * sizeof(int));
    int m = 0;
    uint8_t cur = col[st];
    int cnt = 1;
    for (int k = 1; k < p; k++) {
        uint8_t c = col[(st + k) % p];
        if (c == cur) {
            cnt++;
        } else {
            rc[m] = cur;
            rl[m] = cnt;
            m++;
            cur = c;
            cnt = 1;
        }
    }
    rc[m] = cur;
    rl[m] = cnt;
    m++;

    uint8_t *bad = (uint8_t *)malloc((size_t)m);
    int first_good = -1;
    for (int i = 0; i < m; i++) {
        uint8_t a = rc[(i + m - 1) % m];
        uint8_t c = rc[(i + 1) % m];
        int r = rl[i];
        bad[i] = (uint8_t)(((r & 1) && a == c) || (!(r & 1) && a != c));
        if (!bad[i] && first_good < 0) first_good = i;
    }

    int add = 0;
    if (first_good < 0) {
        add = (m + 1) / 2;
    } else {
        int run = 0;
        for (int s = 0; s < m; s++) {
            if (bad[(first_good + s) % m]) {
                run++;
            } else {
                add += (run + 1) / 2;
                run = 0;
            }
        }
        add += (run + 1) / 2;
    }
    free(rc);
    free(rl);
    free(bad);
    return p + add;
}

typedef struct {
    int p;
    int W_dp;
    int W_br;
    int nb1;
    int nb2;
    int nb3;
    int nic;
    int ncomb5;
    int rmax;
    int worst_r;
    int64_t min_margin_pure;
    int64_t min_margin_lip;
    int ok_dp_br;
    int ok_weil;
    int ok_pure_win5;
    int ok_lip;
    int ok_comb_split;
} PRes;

static int g_primes[MAX_PRIMES];
static PRes g_res[MAX_PRIMES];
static int g_nprimes = 0;
static int g_next = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void check_prime(int idx) {
    int p = g_primes[idx];
    int g = prim_root(p);
    uint8_t *cub = (uint8_t *)malloc((size_t)p);
    cub[0] = 0;
    uint64_t x = 1;
    for (int i = 0; i < p - 1; i++) {
        cub[x] = (uint8_t)(i % 3);
        x = (x * (uint64_t)g) % (uint64_t)p;
    }

    int w_dp = compute_W_Ddom_dp(cub, p);
    int w_br = compute_W_Ddom_badrun(cub, p);

    /* Exact valid windows strictly excluding x = 0:
     *   S_3 = {1, ..., p - 3}
     *   S_4 = {1, ..., p - 4}
     *   S_5 = {1, ..., p - 5}
     */
    int nb1 = 0, nb2 = 0, nb3 = 0, nic = 0, ncomb5 = 0;
    for (int i = 1; i <= p - 3; i++) {
        uint8_t x0 = cub[i], x1 = cub[i + 1], x2 = cub[i + 2];
        if (x0 == x2 && x0 != x1) nb1++;
    }
    for (int i = 1; i <= p - 4; i++) {
        uint8_t x0 = cub[i], x1 = cub[i + 1], x2 = cub[i + 2], x3 = cub[i + 3];
        if (x1 == x2 && x0 != x1 && x3 != x1 && x0 != x3) nb2++;
    }
    for (int i = 1; i <= p - 5; i++) {
        uint8_t x0 = cub[i], x1 = cub[i + 1], x2 = cub[i + 2], x3 = cub[i + 3], x4 = cub[i + 4];
        int c1 = (x0 == x2 && x0 != x1);
        int c2 = (x1 == x2 && x0 != x1 && x3 != x1 && x0 != x3);
        int c3 = (x1 == x2 && x2 == x3 && x0 == x4 && x0 != x1);
        int ci = (x0 == x4 && x1 == x3 && x0 != x1 && x1 != x2 && x0 != x2);
        if (c3) nb3++;
        if (ci) nic++;
        ncomb5 += c1 + c2 + c3 + ci;
    }
    free(cub);

    /* Verify TB and UR Weil lower bounds with sp = isqrt(p) + 1 >= sqrt(p) */
    int64_t sp = (int64_t)isqrt_int(p) + 1;
    int64_t pi = (int64_t)p;
    int ok_weil = 1;
    if (81LL * nb1 < 18LL * pi - 36LL * sp - 198LL) ok_weil = 0;
    if (81LL * nb1 < 18LL * pi - 18LL * sp - 216LL) ok_weil = 0;
    if (81LL * nb2 <  6LL * pi - 144LL * sp - 186LL) ok_weil = 0;
    if (81LL * nb2 <  6LL * pi -  84LL * sp - 246LL) ok_weil = 0;
    if (81LL * ncomb5 < 28LL * pi - 384LL * sp - 716LL) ok_weil = 0;
    if (81LL * ncomb5 < 28LL * pi - 238LL * sp - 862LL) ok_weil = 0;

    /* Check ALL r >= 0 up to rmax = floor((23*p - 555)/516); for r > rmax,
     * 516*r >= 23*p - 554 => 3*D >= p + 3*r + 2 alone implies 172*D >= 65*p - 70!
     */
    int rmax = (23 * p - 555 >= 0) ? ((23 * p - 555) / 516) : -1;
    int64_t target = 65LL * pi - 70LL;
    int64_t min_margin_pure = 1000000000000LL;
    int64_t min_margin_lip = 1000000000000LL;
    int worst_r = -1;
    int ok_pure_win5 = 1;
    int ok_lip = 1;
    int ok_comb_split = 1;

    /* Also check r = rmax + 1 explicitly to certify the cutoff */
    int r_check_max = (rmax >= 0) ? (rmax + 2) : 2;
    for (int r = 0; r <= r_check_max; r++) {
        int64_t ri = (int64_t)r;
        int64_t D_d0 = (pi + 3LL * ri + 2LL + 2LL) / 3LL;
        int64_t D_lb_pure = D_d0;
        int64_t D_lb_lip = D_d0;
        if (5LL * ri <= pi - 1LL) {
            int64_t denom = 6LL * (pi - 1LL);
            int64_t rhs_sep = 2LL * pi * (pi - 1LL)
                            + (pi - 1LL - 3LL * ri) * (int64_t)nb1
                            + (pi - 1LL - 4LL * ri) * (int64_t)nb2
                            + (pi - 1LL - 5LL * ri) * (int64_t)(nb3 + nic);
            int64_t rhs_split = 2LL * pi * (pi - 1LL)
                              + (pi - 1LL - 5LL * ri) * (int64_t)ncomb5
                              + 2LL * ri * (int64_t)nb1
                              + ri * (int64_t)nb2;
            if (rhs_sep < rhs_split) ok_comb_split = 0;
            int64_t D_w5 = (rhs_sep + denom - 1LL) / denom;
            if (D_w5 > D_lb_pure) D_lb_pure = D_w5;
        }
        int64_t D_lip = ((int64_t)w_dp - ri + 2LL) / 3LL;
        if (D_lip > D_lb_lip) D_lb_lip = D_lip;

        int64_t m_pure = 172LL * D_lb_pure - target;
        int64_t m_lip = 172LL * D_lb_lip - target;
        if (m_pure < min_margin_pure) {
            min_margin_pure = m_pure;
            worst_r = r;
        }
        if (m_lip < min_margin_lip) min_margin_lip = m_lip;
        if (m_pure < 0) ok_pure_win5 = 0;
        if (m_lip < 0) ok_lip = 0;
    }

    g_res[idx].p = p;
    g_res[idx].W_dp = w_dp;
    g_res[idx].W_br = w_br;
    g_res[idx].nb1 = nb1;
    g_res[idx].nb2 = nb2;
    g_res[idx].nb3 = nb3;
    g_res[idx].nic = nic;
    g_res[idx].ncomb5 = ncomb5;
    g_res[idx].rmax = rmax;
    g_res[idx].worst_r = worst_r;
    g_res[idx].min_margin_pure = min_margin_pure;
    g_res[idx].min_margin_lip = min_margin_lip;
    g_res[idx].ok_dp_br = (w_dp == w_br);
    g_res[idx].ok_weil = ok_weil;
    g_res[idx].ok_pure_win5 = ok_pure_win5;
    g_res[idx].ok_lip = ok_lip;
    g_res[idx].ok_comb_split = ok_comb_split;
}

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&g_mtx);
        int idx = g_next++;
        pthread_mutex_unlock(&g_mtx);
        if (idx >= g_nprimes) break;
        check_prime(idx);
    }
    return NULL;
}

int main(void) {
    for (int p = 7; p <= MAX_P; p += 6) {
        if (is_prime(p)) g_primes[g_nprimes++] = p;
    }
    printf("Wave 190 Patch 1 Strict C99 Certifier: %d primes p = 6m + 1 <= %d\n", g_nprimes, MAX_P);

    pthread_t th[8];
    for (int t = 0; t < 8; t++) pthread_create(&th[t], NULL, worker, NULL);
    for (int t = 0; t < 8; t++) pthread_join(th[t], NULL);

    int fail_dp_br = 0, fail_weil = 0, fail_pure = 0, fail_lip = 0, fail_split = 0;
    int64_t global_min_margin = 1000000000000LL;
    int global_min_p = 0, global_min_r = 0;

    printf("\nSmall-prime & Wave 187 witness receipts:\n");
    for (int i = 0; i < g_nprimes; i++) {
        PRes r = g_res[i];
        if (!r.ok_dp_br) fail_dp_br++;
        if (!r.ok_weil) fail_weil++;
        if (!r.ok_pure_win5) {
            fail_pure++;
            printf("  [FAIL PURE WIN5] p=%d worst_r=%d margin=%lld\n", r.p, r.worst_r, (long long)r.min_margin_pure);
        }
        if (!r.ok_lip) fail_lip++;
        if (!r.ok_comb_split) fail_split++;
        if (r.min_margin_pure < global_min_margin) {
            global_min_margin = r.min_margin_pure;
            global_min_p = r.p;
            global_min_r = r.worst_r;
        }
        if (r.p == 7 || r.p == 13 || r.p == 19 || r.p == 31 || r.p == 37 || r.p == 43 || r.p == 61) {
            printf("  p=%2d: W_DP=%2d (==W_BR), B1=%2d, B2=%d, B3=%d, I_cab=%d, rmax=%2d, min_margin_pure=+%lld (at r=%d)\n",
                   r.p, r.W_dp, r.nb1, r.nb2, r.nb3, r.nic, r.rmax, (long long)r.min_margin_pure, r.worst_r);
        }
    }

    /* Explicitly verify Wave 187 counterexample witnesses (p=37, r=2) and (p=61, r=2) */
    int64_t d37 = (37 + 3 * 2 + 2 + 2) / 3;
    int64_t d61 = (61 + 3 * 2 + 2 + 2) / 3;
    printf("\nExplicit Wave 187 counterexample witnesses:\n");
    printf("  p=37, r=2 (g=e=3): D_min >= %lld => 172*D_min >= %lld >= 65*37 - 70 = %lld (margin +%lld)\n",
           (long long)d37, (long long)(172 * d37), (long long)(65 * 37 - 70), (long long)(172 * d37 - (65 * 37 - 70)));
    printf("  p=61, r=2 (g=e=3): D_min >= %lld => 172*D_min >= %lld >= 65*61 - 70 = %lld (margin +%lld)\n",
           (long long)d61, (long long)(172 * d61), (long long)(65 * 61 - 70), (long long)(172 * d61 - (65 * 61 - 70)));

    /* Verify closed-form TB (p >= 38,825 Lean sp; 38,453 exact) and UR (p >= 15,394 Lean sp; 15,174 exact)
     * overlap with certified range [7, 50000] with ZERO gaps! */
    int fail_tb_overlap = 0, fail_ur_overlap = 0;
    for (int p = 38825; p <= MAX_P; p++) {
        int64_t sp = (int64_t)isqrt_int(p) + 1;
        if (127LL * p < 24768LL * sp + 26638LL) fail_tb_overlap++;
    }
    for (int p = 15394; p <= MAX_P; p++) {
        int64_t sp = (int64_t)isqrt_int(p) + 1;
        if (127LL * p < 15351LL * sp + 36055LL) fail_ur_overlap++;
    }

    printf("\nSUMMARY (%d primes p = 6m + 1 <= %d):\n", g_nprimes, MAX_P);
    printf("  DP == BadRun cross-check failures     : %d / %d\n", fail_dp_br, g_nprimes);
    printf("  Weil bound (TB & UR) failures         : %d / %d\n", fail_weil, g_nprimes);
    printf("  Split >= Separate monotonicity fails  : %d / %d\n", fail_split, g_nprimes);
    printf("  PURE Galois-avg win5 ALL-r failures   : %d / %d (global min margin +%lld at p=%d, r=%d)\n",
           fail_pure, g_nprimes, (long long)global_min_margin, global_min_p, global_min_r);
    printf("  Lipschitz W(S_cub)-r ALL-r failures   : %d / %d\n", fail_lip, g_nprimes);
    printf("  Closed-form TB overlap [38825..50000] : %d failures\n", fail_tb_overlap);
    printf("  Closed-form UR overlap [15394..50000] : %d failures\n", fail_ur_overlap);

    if (fail_dp_br || fail_weil || fail_pure || fail_split || fail_tb_overlap || fail_ur_overlap) {
        fprintf(stderr, "CERTIFICATION FAILED!\n");
        return 1;
    }
    printf("=== WAVE 190 PATCH 1 C99 CERTIFICATION 100%% PASS ===\n");
    return 0;
}
