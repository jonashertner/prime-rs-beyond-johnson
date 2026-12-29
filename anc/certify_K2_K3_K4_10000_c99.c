#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Wave 158 Mission 2 C99 Explorer:
 * 1. Test F_2(z) (K_2) at full size m_z = (p - 3)/4 across ALL odd primes 7 <= p <= 10000!
 *    Check: Does full-size det H_{m_z}(F_2(z)) EVER vanish mod p?! And what is max Pade jump?
 *    Also check H_{m_z}(F_2(z)) vs H_{m_z+1}(A(y)^2) mod p!
 * 2. Test F_4(z) (K_4) at full size m_z = (p - 5)/4 across ALL odd primes 11 <= p <= 2000!
 * 3. Test E_3(y) and O_3(y) (Mobius block splitting of K_3!) across ALL odd primes 7 <= p <= 4000!
 */

static inline int64_t mod_pow(int64_t a, int64_t e, int64_t m) {
    int64_t r = 1 % m;
    a %= m;
    if (a < 0) a += m;
    while (e > 0) {
        if (e & 1) r = (r * a) % m;
        a = (a * a) % m;
        e >>= 1;
    }
    return r;
}

static int is_prime(int n) {
    if (n < 2) return 0;
    for (int d = 2; d * d <= n; d++) if (n % d == 0) return 0;
    return 1;
}

static void bm_hankel_stats(const int *s, int n, int p,
                            int *out_rank, int *out_max_jump, int *out_kmax) {
    int N = 2 * n - 1;
    int *C = calloc((size_t)(N + 2), sizeof(int));
    int *B = calloc((size_t)(N + 2), sizeof(int));
    int *T = calloc((size_t)(N + 2), sizeof(int));
    C[0] = 1;
    B[0] = 1;
    int L = 0, m = 1, b = 1, max_jump = 0, kmax = 0;

    for (int t = 0; t < N; t++) {
        int64_t d = s[t];
        for (int i = 1; i <= L; i++) {
            d = (d + (int64_t)C[i] * s[t - i]) % p;
        }
        if (d == 0) {
            m++;
        } else {
            memcpy(T, C, (size_t)(N + 2) * sizeof(int));
            int64_t coef = (d * mod_pow(b, p - 2, p)) % p;
            for (int i = 0; i <= N - m; i++) {
                if (B[i]) {
                    int64_t v = C[i + m] - coef * B[i];
                    v %= p;
                    if (v < 0) v += p;
                    C[i + m] = (int)v;
                }
            }
            if (2 * L <= t) {
                int newL = t + 1 - L;
                int jump = newL - L;
                if (jump > max_jump) max_jump = jump;
                L = newL;
                memcpy(B, T, (size_t)(N + 2) * sizeof(int));
                b = (int)d;
                m = 1;
            } else {
                m++;
            }
        }
        if (t % 2 == 0) {
            int k = t / 2 + 1;
            if (L == k) kmax = k;
        }
    }
    *out_rank = (L <= n) ? L : (2 * n - L);
    *out_max_jump = max_jump;
    *out_kmax = kmax;
    free(C); free(B); free(T);
}

/* Compute A(y)^2 mod p in O(N) time!!
 * Recall a_n = [y^n] A(y)^2 = (1/(n+1)) * sum_{k=0}^n 1/(2k+1) mod p!
 * By Jacobi-Norlund duality, det H_r^{(2)}(A(y)^{-2}) == +- det H_{r+1}^{(0)}(A(y)^{+2})!!
 *Wait: compute BOTH F_2(z) (via t^2/z inversion) AND A(y)^2 (O(p)!) to double-check AND blaze to p = 10000!
 */
static void compute_A2_O_p(int p, int *A2, int len) {
    /* A2[n] = (1/(n+1)) * sum_{k=0}^n 1/(2k+1) mod p for 0 <= n < len (requires 2*len - 1 < p!) */
    int64_t O_sum = 0;
    for (int n = 0; n < len; n++) {
        O_sum = (O_sum + mod_pow(2 * n + 1, p - 2, p)) % p;
        A2[n] = (int)((O_sum * mod_pow(n + 1, p - 2, p)) % p);
    }
}

/* Compute E_3(y) and O_3(y) from A(y)^{-3} mod p!
 * Wait: A(y) = sum_{k>=0} y^k / (2k+1). A(y)^{-1} takes O(N^2), then cube takes O(N^2).
 */
static void compute_Ainv_powers(int p, int N, int *Ainv2, int *Ainv3, int *Ainv4) {
    int *A = calloc((size_t)N, sizeof(int));
    int *Ainv = calloc((size_t)N, sizeof(int));
    for (int k = 0; k < N; k++) A[k] = (int)mod_pow(2 * k + 1, p - 2, p);
    Ainv[0] = 1;
    for (int k = 1; k < N; k++) {
        int64_t s = 0;
        for (int i = 1; i <= k; i++) s = (s + (int64_t)A[i] * Ainv[k - i]) % p;
        Ainv[k] = (int)((p - s) % p);
    }
    for (int k = 0; k < N; k++) {
        int64_t s = 0;
        for (int i = 0; i <= k; i++) s = (s + (int64_t)Ainv[i] * Ainv[k - i]) % p;
        Ainv2[k] = (int)s;
    }
    if (Ainv3) {
        for (int k = 0; k < N; k++) {
            int64_t s = 0;
            for (int i = 0; i <= k; i++) s = (s + (int64_t)Ainv2[i] * Ainv[k - i]) % p;
            Ainv3[k] = (int)s;
        }
    }
    if (Ainv4) {
        for (int k = 0; k < N; k++) {
            int64_t s = 0;
            for (int i = 0; i <= k; i++) s = (s + (int64_t)Ainv2[i] * Ainv2[k - i]) % p;
            Ainv4[k] = (int)s;
        }
    }
    free(A); free(Ainv);
}

int main(void) {
    /* PART 1: Blaze K_2 (via O(p) dual A(y)^2!) up to p = 10000!!
     * Wait: check size! For F_2(z) of size mz = (p - 3)/4, dual H_{mz+1}^{(0)}(A(y)^2) has size n = mz + 1!
     * It uses A2[0 .. 2*mz] where 2*mz <= (p - 3)/2, so 2*(2*mz) + 1 <= p - 2 < p! ALWAYS DEFINED MOD p!!
     * WAIT A SECOND!! Check whether H_{mz+1}^{(0)}(A(y)^2) has EXACT SAME leading principal minor nonvanishing
     * AND exact same rank/drops as H_{mz}^{(2)}(A(y)^{-2})! Let's cross-verify for ALL p <= 500 first!
     */
    int *A2 = malloc(10005 * sizeof(int));
    int *Ainv2 = malloc(5005 * sizeof(int));
    int *Ainv3 = malloc(5005 * sizeof(int));
    int *Ainv4 = malloc(5005 * sizeof(int));

    int total_p = 0, full_A2 = 0, drop_A2 = 0, max_jmp_A2 = 0, worst_p_A2 = 0;
    int cross_ok = 0;
    printf("=== PART 1: BLAZING K_2 (DUAL A(y)^2) ACROSS ALL ODD PRIMES 7 <= p <= 10000 ===\n");
    for (int p = 7; p <= 10000; p += 2) {
        if (!is_prime(p)) continue;
        total_p++;
        int mz = (p - 3) / 4;
        if (mz < 1) continue;
        compute_A2_O_p(p, A2, 2 * mz + 1);
        int rk, jmp, kmax;
        bm_hankel_stats(A2, mz + 1, p, &rk, &jmp, &kmax);
        if (p <= 400) {
            /* Cross-check against direct A(y)^{-2} shifted by 2 */
            compute_Ainv_powers(p, 2 * mz + 2, Ainv2, NULL, NULL);
            int rk_d, jmp_d, kmax_d;
            bm_hankel_stats(Ainv2 + 2, mz, p, &rk_d, &jmp_d, &kmax_d);
            /* Note: det H_r^(2)(A^-2) == +- det H_{r+1}^(0)(A^2), so kmax == kmax_d + 1, jmp == jmp_d! */
            if (kmax != kmax_d + 1 || jmp != jmp_d) {
                fprintf(stderr, "DUAL MISMATCH at p=%d: A2(rk=%d,jmp=%d,kmax=%d) vs Ainv2(rk=%d,jmp=%d,kmax=%d)\n",
                        p, rk, jmp, kmax, rk_d, jmp_d, kmax_d);
                return 2;
            }
            cross_ok++;
        }
        if (rk == mz + 1) full_A2++;
        else {
            drop_A2++;
            printf("  [K_2 FULL-SIZE DROP!!] p=%d, mz=%d, rk_dual=%d/%d (rk_F2=%d/%d), kmax_F2=%d, max_jump=%d\n",
                   p, mz, rk, mz + 1, rk - 1, mz, kmax - 1, jmp);
        }
        if (jmp > max_jmp_A2) { max_jmp_A2 = jmp; worst_p_A2 = p; }
    }
    printf("K_2 (7 <= p <= 10000): %d primes checked (dual cross-verified %d/%d p<=400), full_rank=%d/%d, drops=%d, MAX Pade jump=%d (at p=%d)\n",
           total_p, cross_ok, cross_ok, full_A2, total_p, drop_A2, max_jmp_A2, worst_p_A2);

    /* PART 2: Check E_3, O_3 (K_3) and B_4 (K_4) up to p = 2000 */
    printf("\n=== PART 2: E_3, O_3 (K_3) AND B_4 (K_4) ACROSS ALL ODD PRIMES 11 <= p <= 2000 ===\n");
    int tot2 = 0;
    int e3_max_j = 0, o3_max_j = 0, b4_max_j = 0;
    int e3_wp = 0, o3_wp = 0, b4_wp = 0;
    int e3_drop = 0, o3_drop = 0, b4_drop = 0;
    for (int p = 11; p <= 2000; p += 2) {
        if (!is_prime(p)) continue;
        tot2++;
        /* For K_3: K = (p-5)/2 -> E_3 size = (K+1)/2 (shift 2), O_3 size = K/2 (shift 3) */
        /* For K_4: K = (p-7)/2 -> B_4 size = K/2 (shift 3 in A(y)^{-4}!) */
        int k3 = (p - 5) / 2;
        int mE = (k3 + 1) / 2;
        int mO = k3 / 2;
        int mB4 = (p - 7) / 4;
        int Nneed = 2 * mE + 4;
        if (2 * mO + 5 > Nneed) Nneed = 2 * mO + 5;
        if (2 * mB4 + 5 > Nneed) Nneed = 2 * mB4 + 5;
        if (2 * Nneed - 1 >= p) Nneed = (p - 1) / 2;
        compute_Ainv_powers(p, Nneed, Ainv2, Ainv3, Ainv4);

        if (mE >= 1 && 2 + 2 * mE - 1 <= Nneed) {
            int r, j, km;
            bm_hankel_stats(Ainv3 + 2, mE, p, &r, &j, &km);
            if (r < mE) e3_drop++;
            if (j > e3_max_j) { e3_max_j = j; e3_wp = p; }
        }
        if (mO >= 1 && 3 + 2 * mO - 1 <= Nneed) {
            int r, j, km;
            bm_hankel_stats(Ainv3 + 3, mO, p, &r, &j, &km);
            if (r < mO) o3_drop++;
            if (j > o3_max_j) { o3_max_j = j; o3_wp = p; }
        }
        if (mB4 >= 1 && 3 + 2 * mB4 - 1 <= Nneed) {
            int r, j, km;
            bm_hankel_stats(Ainv4 + 3, mB4, p, &r, &j, &km);
            if (r < mB4) b4_drop++;
            if (j > b4_max_j) { b4_max_j = j; b4_wp = p; }
        }
    }
    printf("Primes 11 <= p <= 2000 (%d primes):\n", tot2);
    printf("  E_3 (K_3 even block): drops=%d, max_jump=%d (at p=%d)\n", e3_drop, e3_max_j, e3_wp);
    printf("  O_3 (K_3 odd  block): drops=%d, max_jump=%d (at p=%d)\n", o3_drop, o3_max_j, o3_wp);
    printf("  B_4 (K_4 block)     : drops=%d, max_jump=%d (at p=%d)\n", b4_drop, b4_max_j, b4_wp);

    free(A2); free(Ainv2); free(Ainv3); free(Ainv4);
    return 0;
}
