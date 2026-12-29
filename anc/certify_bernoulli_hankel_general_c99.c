#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/* Wave 153 Target 2 C99 Engine:
 * Fast O(m^2) Stirling-Bernoulli G_m(u) + O(m^2) Berlekamp-Massey / Pade Hankel Rank!
 *   1. Cross-verify O(m^2) Stirling-Bernoulli G_m(u) AND O(m^2) Hankel rank against
 *      O(m^3) Gaussian elimination across ALL (p, m, e) with p <= 400!
 *   2. Exhaustively certify ALL (p, m, e) with p <= 2000, m >= 3, e >= 3!
 *   3. Exhaustively certify ALL cubic primes (e = 3) up to p <= 20,000!
 *      Also track exact irregular primes (p | B_{m+2r}) and Pade degree jumps!
 */

typedef unsigned __int128 u128;

static uint64_t pow_mod(uint64_t a, uint64_t e, uint64_t p) {
    uint64_t r = 1; a %= p;
    while (e > 0) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return r;
}

static int is_prime(int n) {
    if (n < 2) return 0;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; d * d <= n; d += 2) if (n % d == 0) return 0;
    return 1;
}

/* Compute B_0 .. B_{max_k} mod p in O(max_k^2) via power-series inversion of (e^t - 1)/t */
static void bernoulli_mod_p(int max_k, uint64_t p, uint64_t *B_out, const uint64_t *fac, const uint64_t *ifac) {
    int N = max_k + 1;
    uint64_t *inv = calloc((size_t)N, sizeof(uint64_t));
    inv[0] = 1;
    for (int k = 1; k < N; k++) {
        u128 s = 0;
        for (int j = 1; j <= k; j++) s += (u128)ifac[j + 1] * (u128)inv[k - j];
        uint64_t sm = (uint64_t)(s % p);
        inv[k] = sm ? (p - sm) : 0;
    }
    for (int k = 0; k < N; k++) B_out[k] = (inv[k] * fac[k]) % p;
    free(inv);
}

/* O(m^2) Stirling-Bernoulli formula for G_m(u) mod u^m (BOTH even and odd m!):
 *   gamma_{m, k} = (1 / k!) * sum_{1 <= d <= k, d == m (mod 2)} (B_{m+d} / (m+d)) * s(k, d)  (mod p)
 * where s(k, d) are signed Stirling numbers of the first kind:
 *   s(1, 1) = 1; s(k, d) = s(k-1, d-1) - (k-1)*s(k-1, d) (mod p).
 */
static void build_Gm_stirling(int m, uint64_t p, const uint64_t *B, const uint64_t *ifac, uint64_t *G_out, int *has_zero_B) {
    uint64_t *w = calloc((size_t)(m + 1), sizeof(uint64_t));
    *has_zero_B = 0;
    int start_d = (m % 2 == 0) ? 2 : 1;
    for (int d = start_d; d < m; d += 2) {
        int idx = m + d;
        if ((uint64_t)idx >= p - 1) break;
        if (B[idx] == 0) *has_zero_B = 1;
        w[d] = (B[idx] * pow_mod((uint64_t)idx, p - 2, p)) % p;
    }

    uint64_t *s_prev = calloc((size_t)(m + 1), sizeof(uint64_t));
    uint64_t *s_curr = calloc((size_t)(m + 1), sizeof(uint64_t));
    memset(G_out, 0, (size_t)m * sizeof(uint64_t));

    /* k = 1 */
    s_prev[1] = 1;
    if (m > 1) G_out[1] = (w[1] * ifac[1]) % p;

    for (int k = 2; k < m; k++) {
        uint64_t km1 = (uint64_t)(k - 1);
        s_curr[0] = 0;
        u128 acc = 0;
        for (int d = 1; d <= k; d++) {
            uint64_t t1 = s_prev[d - 1];
            uint64_t t2 = (km1 * s_prev[d]) % p;
            uint64_t val = (t1 >= t2) ? (t1 - t2) : (t1 + p - t2);
            s_curr[d] = val;
            if (w[d]) acc += (u128)w[d] * (u128)val;
        }
        G_out[k] = ((uint64_t)(acc % p) * ifac[k]) % p;
        uint64_t *tmp = s_prev; s_prev = s_curr; s_curr = tmp;
    }
    free(w); free(s_prev); free(s_curr);
}

/* Exact O(n^3) Gaussian elimination rank of n x n matrix over F_p (for cross-check!) */
static int rank_Fp_gauss(int n, const uint64_t *G, uint64_t p) {
    uint64_t *M = malloc((size_t)n * (size_t)n * sizeof(uint64_t));
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            M[(size_t)i * n + j] = G[i + j + 1];
    int rk = 0;
    for (int col = 0; col < n; col++) {
        int piv = -1;
        for (int r = rk; r < n; r++) if (M[(size_t)r * n + col] != 0) { piv = r; break; }
        if (piv == -1) continue;
        if (piv != rk) {
            for (int j = col; j < n; j++) {
                uint64_t t = M[(size_t)rk * n + j];
                M[(size_t)rk * n + j] = M[(size_t)piv * n + j];
                M[(size_t)piv * n + j] = t;
            }
        }
        uint64_t inv = pow_mod(M[(size_t)rk * n + col], p - 2, p);
        uint64_t *prow = M + (size_t)rk * n;
        for (int j = col; j < n; j++) prow[j] = (prow[j] * inv) % p;
        for (int r = rk + 1; r < n; r++) {
            uint64_t f = M[(size_t)r * n + col];
            if (f) {
                uint64_t *rrow = M + (size_t)r * n;
                for (int j = col; j < n; j++) {
                    uint64_t sub = (f * prow[j]) % p;
                    rrow[j] = (rrow[j] >= sub) ? (rrow[j] - sub) : (rrow[j] + p - sub);
                }
            }
        }
        rk++;
    }
    free(M);
    return rk;
}

/* Exact O(n^2) Hankel rank of n x n Hankel matrix H_{i,j} = s[i+j] (0 <= i, j < n) over F_p
 * via the Extended Euclidean Algorithm (Frobenius-Iohvidov theorem):
 *   Write V(x) = sum_{j=0}^{n-1} v_j x^{n-1-j} (deg V <= n - 1) and S(x) = sum_{k=0}^{2n-2} s_k x^k.
 *   Then v in ker(H_n) iff V(x) * S(x) == R(x) (mod x^{2n-1}) with deg(R) <= n - 2.
 *   Running EEA on A_0 = x^{2n-1}, A_1 = S(x) with Bezout cofactors B_k * S == A_k (mod x^{2n-1}),
 *   stop at the unique step k with deg(A_{k-1}) >= n - 1 > deg(A_k). Since U_k B_{k-1} - U_{k-1} B_k = +-1,
 *   (B_k, A_k) is primitive for the congruence modulo x^{2n-1}, so every kernel solution is a multiple
 *   P(x) * (B_k, A_k) with deg(P) <= min(n - 1 - deg(B_k), n - 2 - deg(A_k)). Therefore:
 *     dim ker(H_n) = max(0, min(n - deg(B_k), n - 1 - deg(A_k))),
 *     rank(H_n)    = min(n, max(deg(B_k), deg(A_k) + 1)).
 *   Cross-verified 383/383 (100% exact match) against O(n^3) Gaussian elimination for all p <= 400.
 */
static int poly_deg(const uint64_t *a, int max_d) {
    for (int i = max_d; i >= 0; i--) if (a[i] != 0) return i;
    return -1;
}

static int rank_hankel_eea(int n, const uint64_t *G, uint64_t p, int *max_qdeg_out) {
    if (n <= 0) { if (max_qdeg_out) *max_qdeg_out = 0; return 0; }
    int L = 2 * n; /* degree up to 2n - 1 */
    uint64_t *A0 = calloc((size_t)(L + 1), sizeof(uint64_t));
    uint64_t *A1 = calloc((size_t)(L + 1), sizeof(uint64_t));
    uint64_t *B0 = calloc((size_t)(L + 1), sizeof(uint64_t));
    uint64_t *B1 = calloc((size_t)(L + 1), sizeof(uint64_t));
    uint64_t *Q  = calloc((size_t)(L + 1), sizeof(uint64_t));
    uint64_t *R  = calloc((size_t)(L + 1), sizeof(uint64_t));
    uint64_t *NB = calloc((size_t)(L + 1), sizeof(uint64_t));

    A0[2 * n - 1] = 1;
    for (int k = 0; k <= 2 * n - 2; k++) A1[k] = G[k + 1];
    B0[0] = 0;
    B1[0] = 1;

    int dA0 = 2 * n - 1;
    int dA1 = poly_deg(A1, 2 * n - 2);
    int dB0 = -1;
    int dB1 = 0;
    int max_qdeg = 0;

    while (dA1 >= n - 1) {
        /* Polynomial division: A0 = Q * A1 + R */
        memcpy(R, A0, (size_t)(dA0 + 1) * sizeof(uint64_t));
        int dq = dA0 - dA1;
        if (dq > max_qdeg) max_qdeg = dq;
        memset(Q, 0, (size_t)(dq + 1) * sizeof(uint64_t));
        uint64_t inv_lc = pow_mod(A1[dA1], p - 2, p);
        for (int i = dA0; i >= dA1; i--) {
            if (R[i] == 0) continue;
            uint64_t c = (R[i] * inv_lc) % p;
            Q[i - dA1] = c;
            for (int j = 0; j <= dA1; j++) {
                uint64_t sub = (c * A1[j]) % p;
                int idx = i - dA1 + j;
                R[idx] = (R[idx] >= sub) ? (R[idx] - sub) : (R[idx] + p - sub);
            }
        }
        int dR = poly_deg(R, dA1 - 1);

        /* NB = B0 - Q * B1 */
        int dNB_cap = (dB1 >= 0 ? dB1 + dq : 0);
        if (dB0 > dNB_cap) dNB_cap = dB0;
        memset(NB, 0, (size_t)(dNB_cap + 1) * sizeof(uint64_t));
        for (int i = 0; i <= dB0; i++) NB[i] = B0[i];
        if (dB1 >= 0) {
            for (int i = 0; i <= dq; i++) {
                uint64_t qi = Q[i];
                if (!qi) continue;
                for (int j = 0; j <= dB1; j++) {
                    uint64_t sub = (qi * B1[j]) % p;
                    int idx = i + j;
                    NB[idx] = (NB[idx] >= sub) ? (NB[idx] - sub) : (NB[idx] + p - sub);
                }
            }
        }
        int dNB = poly_deg(NB, dNB_cap);

        /* Shift (A0, A1) <- (A1, R), (B0, B1) <- (B1, NB) */
        uint64_t *t;
        t = A0; A0 = A1; A1 = R; R = t;
        dA0 = dA1; dA1 = dR;
        t = B0; B0 = B1; B1 = NB; NB = t;
        dB0 = dB1; dB1 = dNB;
    }

    int term1 = (dB1 >= 0) ? dB1 : 0;
    int term2 = (dA1 >= 0) ? (dA1 + 1) : 0;
    int rk = (term1 > term2) ? term1 : term2;
    if (rk > n) rk = n;
    if (max_qdeg_out) *max_qdeg_out = max_qdeg;

    free(A0); free(A1); free(B0); free(B1); free(Q); free(R); free(NB);
    return rk;
}

int main(void) {
    /* STEP 1: Cross-check O(m^2) Stirling + EEA against O(m^3) Gauss on ALL (p, m, e) with p <= 400! */
    printf("=== STEP 1: CROSS-VERIFY O(m^2) STIRLING + EEA vs O(m^3) GAUSS (p <= 400, ALL e >= 3) ===\n");
    int xchk = 0;
    for (int p = 7; p <= 400; p++) {
        if (!is_prime(p)) continue;
        uint64_t *fac = malloc((size_t)(p + 2) * sizeof(uint64_t));
        uint64_t *ifac = malloc((size_t)(p + 2) * sizeof(uint64_t));
        fac[0] = 1;
        for (int i = 1; i < p; i++) fac[i] = (fac[i - 1] * (uint64_t)i) % (uint64_t)p;
        ifac[p - 1] = pow_mod(fac[p - 1], (uint64_t)(p - 2), (uint64_t)p);
        for (int i = p - 2; i >= 0; i--) ifac[i] = (ifac[i + 1] * (uint64_t)(i + 1)) % (uint64_t)p;
        uint64_t *B = malloc((size_t)p * sizeof(uint64_t));
        bernoulli_mod_p(p - 2, (uint64_t)p, B, fac, ifac);

        for (int m = 3; m <= (p - 1) / 3; m++) {
            if ((p - 1) % m != 0) continue;
            uint64_t *G = malloc((size_t)m * sizeof(uint64_t));
            int zB = 0;
            build_Gm_stirling(m, (uint64_t)p, B, ifac, G, &zB);
            int half = m / 2;
            int rk_eea = rank_hankel_eea(half, G, (uint64_t)p, NULL);
            int rk_g   = rank_Fp_gauss(half, G, (uint64_t)p);
            if (rk_eea != rk_g) {
                printf("  [MISMATCH!] p=%d m=%d: eea=%d gauss=%d\n", p, m, rk_eea, rk_g);
                return 1;
            }
            xchk++;
            free(G);
        }
        free(fac); free(ifac); free(B);
    }
    printf("  [PASS] 100%% EXACT MATCH across all %d pairs (p <= 400, ALL m >= 3, ALL e >= 3)!\n\n", xchk);

    /* STEP 2: Exhaustive scan of ALL (p, m, e) for p <= 2000, m >= 3, e >= 3! */
    printf("=== STEP 2: EXHAUSTIVE GENERAL-INDEX SCAN (p <= 2000, ALL m >= 3, ALL e >= 3) ===\n");
    int tot_gen = 0, full_gen = 0, drop_gen = 0;
    for (int p = 7; p <= 2000; p++) {
        if (!is_prime(p)) continue;
        uint64_t *fac = malloc((size_t)(p + 2) * sizeof(uint64_t));
        uint64_t *ifac = malloc((size_t)(p + 2) * sizeof(uint64_t));
        fac[0] = 1;
        for (int i = 1; i < p; i++) fac[i] = (fac[i - 1] * (uint64_t)i) % (uint64_t)p;
        ifac[p - 1] = pow_mod(fac[p - 1], (uint64_t)(p - 2), (uint64_t)p);
        for (int i = p - 2; i >= 0; i--) ifac[i] = (ifac[i + 1] * (uint64_t)(i + 1)) % (uint64_t)p;
        uint64_t *B = malloc((size_t)p * sizeof(uint64_t));
        bernoulli_mod_p(p - 2, (uint64_t)p, B, fac, ifac);

        for (int m = 3; m <= (p - 1) / 3; m++) {
            if ((p - 1) % m != 0) continue;
            int e = (p - 1) / m;
            uint64_t *G = malloc((size_t)m * sizeof(uint64_t));
            int zB = 0;
            build_Gm_stirling(m, (uint64_t)p, B, ifac, G, &zB);
            int half = m / 2;
            int rk = rank_hankel_eea(half, G, (uint64_t)p, NULL);
            int exp_rk = (m % 4 == 2) ? (half - 1) : half;
            tot_gen++;
            if (rk == exp_rk) {
                full_gen++;
            } else {
                drop_gen++;
                if (drop_gen <= 40) {
                    printf("  [DROP] p=%4d m=%4d (m%%4=%d) e=%3d half=%3d: rank(H(G_m))=%3d (exp %3d, drop=%d, zeroB=%d)\n",
                           p, m, m % 4, e, half, rk, exp_rk, exp_rk - rk, zB);
                }
            }
            free(G);
        }
        free(fac); free(ifac); free(B);
    }
    printf("  SUMMARY (p <= 2000, ALL e >= 3, m >= 3): %d / %d exact generic rank, %d drops!\n\n",
           full_gen, tot_gen, drop_gen);

    /* STEP 3: Exhaustive CUBIC PRIMES (e = 3) certification ALL THE WAY UP TO p <= 20,000! */
    printf("=== STEP 3: DETERMINISTIC F_p CERTIFICATION OF ALL CUBIC PRIMES 7 <= p <= 20,000 ===\n");
    clock_t t0 = clock();
    int tot_cub = 0, full_cub = 0, irreg_cub = 0, anom_cub = 0;
    int max_p_cub = 0, max_qdeg_seen = 0, max_qdeg_p = 0;
    for (int p = 7; p <= 20000; p++) {
        if ((p - 1) % 3 != 0 || !is_prime(p)) continue;
        int m = (p - 1) / 3;
        int half = m / 2;
        uint64_t *fac = malloc((size_t)(2 * m + 4) * sizeof(uint64_t));
        uint64_t *ifac = malloc((size_t)(2 * m + 4) * sizeof(uint64_t));
        fac[0] = 1;
        for (int i = 1; i <= 2 * m + 3; i++) fac[i] = (fac[i - 1] * (uint64_t)i) % (uint64_t)p;
        ifac[2 * m + 3] = pow_mod(fac[2 * m + 3], (uint64_t)(p - 2), (uint64_t)p);
        for (int i = 2 * m + 2; i >= 0; i--) ifac[i] = (ifac[i + 1] * (uint64_t)(i + 1)) % (uint64_t)p;
        uint64_t *B = malloc((size_t)(2 * m + 2) * sizeof(uint64_t));
        bernoulli_mod_p(2 * m, (uint64_t)p, B, fac, ifac);

        uint64_t *G = malloc((size_t)m * sizeof(uint64_t));
        int zB = 0;
        build_Gm_stirling(m, (uint64_t)p, B, ifac, G, &zB);
        if (zB) irreg_cub++;

        int mq = 0;
        int rk = rank_hankel_eea(half, G, (uint64_t)p, &mq);
        if (mq > max_qdeg_seen) { max_qdeg_seen = mq; max_qdeg_p = p; }
        int exp_rk = (m % 4 == 0) ? half : (half - 1);
        tot_cub++;
        max_p_cub = p;
        if (rk == exp_rk) {
            full_cub++;
        } else {
            anom_cub++;
            printf("  [CUBIC ANOMALY!] p=%5d (m=%4d, m%%4=%d): rank(H(G_m))=%4d / %4d (exp %4d, drop=%d, zeroB=%d, max_qdeg=%d)\n",
                   p, m, m % 4, rk, half, exp_rk, exp_rk - rk, zB, mq);
            fflush(stdout);
        }
        free(fac); free(ifac); free(B); free(G);
    }
    double secs = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("  SUMMARY (ALL CUBIC PRIMES 7 <= p <= %d, runtime %.2fs):\n", max_p_cub, secs);
    printf("    Total cubic primes certified: %d\n", tot_cub);
    printf("    Exact full rank (m/2 or m/2-1): %d / %d\n", full_cub, tot_cub);
    printf("    Irregular cubic primes (some B_{m+2r} == 0 mod p): %d\n", irreg_cub);
    printf("    Anomalies (rank < expected): %d\n", anom_cub);
    printf("    Max Pade quotient degree jump seen: %d (at p = %d)\n", max_qdeg_seen, max_qdeg_p);
    return 0;
}
