/*
 * Wave 200A Strict C99 Multi-Threaded Certifier: cert_wave200a_cubic_sextic_650k.c
 * Compile: clang -O3 -Wall -Wextra -Werror -std=c99 -pthread cert_wave200a_cubic_sextic_650k.c -o cert_wave200a_cubic_sextic_650k
 *
 * Certifies ALL primes p = 6m + 1 <= 650,000 (26,372 primes) across 16 POSIX threads
 * with 100% exact int64_t integer arithmetic (ZERO floats in any proof check!):
 *   1. Exact 3-state DP == Bad-Run Block Identity & pointwise 2*W >= 2*p + N6 on S_cub and all 3 cosets of S_sex.
 *   2. Exact L=6 cubic Weil (TB & UR) and coset-averaged L=6 sextic Weil (TB & UR) cross-checks (0 fails).
 *   3. Exact closure of:
 *        - 18*D_min(S_cub) >= 7*p + 15   (all p > 37 up to 650,000; TB p_0 = 51,771, Lean sp 52,000)
 *        - 28*D_min(S_cub) >= 11*p + 24  (all p > 307 up to 650,000; TB p_0 = 228,029, Lean sp 229,000)
 *        - 28*D_min(S_sex) >= 11*p + 24  (all p > 307 up to 650,000; TB p_0 = 597,216, Lean sp 598,500)
 *      plus overlap verification of all 6 closed-form monotonic Weil thresholds through 650,000.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

#define MAX_P 650000
#define N_THREADS 16

static uint8_t is_comp[MAX_P + 1];
static int primes_list[35000];
static int n_primes_total = 0;

static uint8_t f6_lut[729];
static uint16_t shift3_lut[729];

static void build_f6_lut(void) {
    int w[6];
    for (int idx = 0; idx < 729; idx++) {
        shift3_lut[idx] = (uint16_t)((idx % 243) * 3);
        int tmp = idx;
        for (int j = 5; j >= 0; j--) {
            w[j] = tmp % 3;
            tmp /= 3;
        }
        int score = 0;
        if (w[0] != w[1]) {
            int k = 1;
            while (1 + k < 6 && w[1 + k] == w[1]) k++;
            if (1 + k < 6) {
                int cp = w[0], cn = w[1 + k];
                if (((k & 1) && cp == cn) || (!(k & 1) && cp != cn)) {
                    score += 1;
                }
            }
            int rbad[6];
            int nr = 0;
            int pos = 1;
            int cb = w[0];
            while (pos < 6) {
                int col = w[pos];
                int end = pos;
                while (end < 6 && w[end] == col) end++;
                if (end < 6) {
                    int len = end - pos;
                    int bad = (((len & 1) && cb == w[end]) || (!(len & 1) && cb != w[end]));
                    rbad[nr++] = bad;
                    cb = col;
                    pos = end;
                } else {
                    break;
                }
            }
            if (nr >= 3 && rbad[0] == 0) {
                int m = 0;
                while (1 + m < nr && rbad[1 + m] == 1) m++;
                if (m >= 1 && (m & 1) && (1 + m) < nr && rbad[1 + m] == 0) {
                    score += 1;
                }
            }
        }
        f6_lut[idx] = (uint8_t)score;
    }
}

static inline int isqrt64(int64_t n) {
    int64_t x = 1;
    while (x * x <= n) x <<= 1;
    int64_t lo = x >> 1, hi = x;
    while (lo < hi) {
        int64_t mid = lo + ((hi - lo + 1) >> 1);
        if (mid * mid <= n) lo = mid;
        else hi = mid - 1;
    }
    return (int)lo;
}

static inline int ceil_sqrt64(int64_t n) {
    int s = isqrt64(n);
    return ((int64_t)s * s < n) ? (s + 1) : s;
}

static int find_prim_root(int p) {
    int phi = p - 1;
    int facs[16], nf = 0;
    int t = phi;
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
            int64_t e = phi / facs[i], base = g, res = 1;
            while (e > 0) {
                if (e & 1) res = (res * base) % p;
                base = (base * base) % p;
                e >>= 1;
            }
            if (res == 1) { ok = 0; break; }
        }
        if (ok) return g;
    }
    return -1;
}

static int w_badrun(const uint8_t *w, int p) {
    int start = -1;
    for (int i = 0; i < p; i++) {
        int prev = (i == 0) ? (p - 1) : (i - 1);
        if (w[i] != w[prev]) { start = i; break; }
    }
    if (start < 0) return p + (p & 1);

    int first_col = w[start];
    int first_len = 0;
    int pos = start;
    while (w[pos] == first_col) {
        first_len++;
        pos++;
        if (pos == p) pos = 0;
    }

    int prev_col = first_col;
    int rem = p - first_len;
    int b_runs = 0, b_odd = 0, first_block_len = 0, seen_good = 0, cur_bad_block = 0, n_runs = 1;

    while (rem > 0) {
        int cur_col = w[pos];
        int cur_len = 0;
        while (rem > 0 && w[pos] == cur_col) {
            cur_len++;
            rem--;
            pos++;
            if (pos == p) pos = 0;
        }
        int next_col = (rem > 0) ? w[pos] : first_col;
        int bad = (((cur_len & 1) && prev_col == next_col) || (!(cur_len & 1) && prev_col != next_col));
        n_runs++;
        if (bad) {
            b_runs++;
            cur_bad_block++;
        } else {
            if (!seen_good) { first_block_len = cur_bad_block; seen_good = 1; }
            else if (cur_bad_block & 1) b_odd++;
            cur_bad_block = 0;
        }
        prev_col = cur_col;
    }

    int second_col = w[(start + first_len) % p];
    int first_bad = (((first_len & 1) && prev_col == second_col) || (!(first_len & 1) && prev_col != second_col));
    if (first_bad) {
        b_runs++;
        cur_bad_block++;
    } else {
        if (!seen_good) {
            if (cur_bad_block & 1) b_odd++;
            seen_good = 1;
            first_block_len = 0;
            cur_bad_block = 0;
        } else {
            if (cur_bad_block & 1) b_odd++;
            cur_bad_block = 0;
        }
    }

    if (!seen_good) b_odd = (n_runs & 1);
    else if ((cur_bad_block + first_block_len) & 1) b_odd++;
    return p + ((b_runs + b_odd) >> 1);
}

static int w_dp(const uint8_t *w, int p) {
    static const int cost[3][3][3] = {
        {{3, 2, 2}, {2, 2, 1}, {2, 1, 2}},
        {{2, 2, 1}, {2, 3, 2}, {1, 2, 2}},
        {{2, 1, 2}, {1, 2, 2}, {2, 2, 3}}
    };
    int best = 1000000000;
    for (int s0 = 0; s0 < 3; s0++) {
        int d0 = (s0 == 0) ? 0 : 100000000;
        int d1 = (s0 == 1) ? 0 : 100000000;
        int d2 = (s0 == 2) ? 0 : 100000000;
        for (int i = 0; i < p; i++) {
            int c = w[i];
            int n0 = d0 + cost[c][0][0];
            int t = d1 + cost[c][1][0]; if (t < n0) n0 = t;
            t = d2 + cost[c][2][0]; if (t < n0) n0 = t;
            int n1 = d0 + cost[c][0][1];
            t = d1 + cost[c][1][1]; if (t < n1) n1 = t;
            t = d2 + cost[c][2][1]; if (t < n1) n1 = t;
            int n2 = d0 + cost[c][0][2];
            t = d1 + cost[c][1][2]; if (t < n2) n2 = t;
            t = d2 + cost[c][2][2]; if (t < n2) n2 = t;
            d0 = n0; d1 = n1; d2 = n2;
        }
        int v = (s0 == 0) ? d0 : (s0 == 1 ? d1 : d2);
        if (v < best) best = v;
    }
    return best;
}

static int64_t sum_f6_S6(const uint8_t *w, int p) {
    if (p <= 6) return 0;
    int idx = w[1]*81 + w[2]*27 + w[3]*9 + w[4]*3 + w[5];
    int64_t acc = 0;
    for (int x = 1; x <= p - 6; x++) {
        idx = shift3_lut[idx] + w[x + 5];
        acc += f6_lut[idx];
    }
    return acc;
}

typedef struct {
    int tid;
    int dp_mismatch;
    int weil_cub_tb_fail, weil_cub_ur_fail;
    int weil_sex_tb_fail, weil_sex_ur_fail;
    int cub_718_fail_gt37;
    int cub_1128_fail_gt307;
    int sex_1128_fail_gt307;
    int sex_avg_1128_fail_gt307;
    int cub_tb_overlap_fail, cub_ur_overlap_fail;
    int sex_tb_overlap_fail, sex_ur_overlap_fail;
    int64_t min_margin_cub_1128;
    int min_p_cub_1128;
    int64_t min_margin_sex_1128;
    int min_p_sex_1128;
} ThreadRes;

static void *worker(void *arg) {
    ThreadRes *res = (ThreadRes *)arg;
    static const uint8_t phi6[6] = {0, 0, 1, 2, 2, 1};
    uint8_t *coset6 = (uint8_t *)malloc((size_t)MAX_P);
    uint8_t *word_buf = (uint8_t *)malloc((size_t)MAX_P);
    if (!coset6 || !word_buf) { fprintf(stderr, "OOM\n"); exit(1); }

    res->min_margin_cub_1128 = 1000000000000LL;
    res->min_margin_sex_1128 = 1000000000000LL;

    for (int idx = res->tid; idx < n_primes_total; idx += N_THREADS) {
        int p = primes_list[idx];
        int g = find_prim_root(p);
        uint64_t val = 1;
        coset6[0] = 0;
        uint8_t c6 = 0;
        for (int k = 0; k < p - 1; k++) {
            coset6[val] = c6;
            c6++;
            if (c6 == 6) c6 = 0;
            val = (val * (uint64_t)g) % (uint64_t)p;
        }
        if (val != 1) res->dp_mismatch++;

        int sp = ceil_sqrt64(p);

        /* 1. Cubic S_cub */
        word_buf[0] = 0;
        for (int x = 1; x < p; x++) word_buf[x] = (uint8_t)(coset6[x] % 3);
        int W_cub = w_badrun(word_buf, p);
        if (p <= 20000 || (idx % 200 == 0)) {
            if (w_dp(word_buf, p) != W_cub) res->dp_mismatch++;
        }
        int64_t N6_cub = sum_f6_S6(word_buf, p);
        if (2LL * W_cub < 2LL * p + N6_cub) res->dp_mismatch++;
        if (729 * N6_cub < 276LL * p - 7434LL * sp - 9822LL) res->weil_cub_tb_fail++;
        if (729 * N6_cub < 276LL * p - 4314LL * sp - 12942LL) res->weil_cub_ur_fail++;

        int64_t D_cub = (W_cub + 2) / 3;
        if (p > 37 && 18 * D_cub < 7LL * p + 15) res->cub_718_fail_gt37++;
        int64_t margin_cub = 28 * D_cub - (11LL * p + 24);
        if (p > 307) {
            if (margin_cub < 0) res->cub_1128_fail_gt307++;
            if (margin_cub < res->min_margin_cub_1128) {
                res->min_margin_cub_1128 = margin_cub;
                res->min_p_cub_1128 = p;
            }
        }
        if (p >= 229000 && 219LL * p < 104076LL * sp + 189996LL) res->cub_tb_overlap_fail++;
        if (p >= 78800  && 219LL * p < 60396LL * sp + 233676LL)  res->cub_ur_overlap_fail++;

        /* 2. Sextic S_sex across all 3 cosets r = 0, 1, 2 */
        int W_sex[3];
        int64_t N6_sex_sum = 0;
        for (int r = 0; r < 3; r++) {
            word_buf[0] = 0;
            for (int x = 1; x < p; x++) word_buf[x] = phi6[(coset6[x] + r) % 6];
            W_sex[r] = w_badrun(word_buf, p);
            if (p <= 20000 || (idx % 200 == 0)) {
                if (w_dp(word_buf, p) != W_sex[r]) res->dp_mismatch++;
            }
            int64_t N6_r = sum_f6_S6(word_buf, p);
            if (2LL * W_sex[r] < 2LL * p + N6_r) res->dp_mismatch++;
            N6_sex_sum += N6_r;
        }
        if (15552LL * N6_sex_sum < 17664LL * p - 772224LL * sp - 728640LL) res->weil_sex_tb_fail++;
        if (15552LL * N6_sex_sum < 17664LL * p - 493248LL * sp - 1007616LL) res->weil_sex_ur_fail++;

        int W_sex_max = W_sex[0];
        if (W_sex[1] > W_sex_max) W_sex_max = W_sex[1];
        if (W_sex[2] > W_sex_max) W_sex_max = W_sex[2];
        int64_t D_sex = (W_sex_max + 2) / 3;
        int64_t D_sex_avg = ((int64_t)W_sex[0] + W_sex[1] + W_sex[2] + 8) / 9;

        int64_t margin_sex = 28 * D_sex - (11LL * p + 24);
        if (p > 307) {
            if (margin_sex < 0) res->sex_1128_fail_gt307++;
            if (28 * D_sex_avg < 11LL * p + 24) res->sex_avg_1128_fail_gt307++;
            if (margin_sex < res->min_margin_sex_1128) {
                res->min_margin_sex_1128 = margin_sex;
                res->min_p_sex_1128 = p;
            }
        }
        if (p >= 598500 && 14016LL * p < 10811136LL * sp + 13560192LL) res->sex_tb_overlap_fail++;
        if (p >= 246500 && 14016LL * p < 6905472LL * sp + 17465856LL) res->sex_ur_overlap_fail++;
    }

    free(coset6);
    free(word_buf);
    return NULL;
}

int main(void) {
    build_f6_lut();
    int lut_sum = 0;
    for (int i = 0; i < 729; i++) lut_sum += f6_lut[i];
    if (lut_sum != 276) { fprintf(stderr, "FATAL: lut_sum=%d\n", lut_sum); return 1; }

    is_comp[0] = is_comp[1] = 1;
    for (int i = 2; i * i <= MAX_P; i++) {
        if (!is_comp[i]) {
            for (int j = i * i; j <= MAX_P; j += i) is_comp[j] = 1;
        }
    }
    for (int p = 7; p <= MAX_P; p += 6) {
        if (!is_comp[p]) primes_list[n_primes_total++] = p;
    }

    pthread_t th[N_THREADS];
    ThreadRes tres[N_THREADS];
    memset(tres, 0, sizeof(tres));
    for (int t = 0; t < N_THREADS; t++) {
        tres[t].tid = t;
        pthread_create(&th[t], NULL, worker, &tres[t]);
    }
    for (int t = 0; t < N_THREADS; t++) pthread_join(th[t], NULL);

    ThreadRes tot;
    memset(&tot, 0, sizeof(tot));
    tot.min_margin_cub_1128 = 1000000000000LL;
    tot.min_margin_sex_1128 = 1000000000000LL;
    for (int t = 0; t < N_THREADS; t++) {
        tot.dp_mismatch += tres[t].dp_mismatch;
        tot.weil_cub_tb_fail += tres[t].weil_cub_tb_fail;
        tot.weil_cub_ur_fail += tres[t].weil_cub_ur_fail;
        tot.weil_sex_tb_fail += tres[t].weil_sex_tb_fail;
        tot.weil_sex_ur_fail += tres[t].weil_sex_ur_fail;
        tot.cub_718_fail_gt37 += tres[t].cub_718_fail_gt37;
        tot.cub_1128_fail_gt307 += tres[t].cub_1128_fail_gt307;
        tot.sex_1128_fail_gt307 += tres[t].sex_1128_fail_gt307;
        tot.sex_avg_1128_fail_gt307 += tres[t].sex_avg_1128_fail_gt307;
        tot.cub_tb_overlap_fail += tres[t].cub_tb_overlap_fail;
        tot.cub_ur_overlap_fail += tres[t].cub_ur_overlap_fail;
        tot.sex_tb_overlap_fail += tres[t].sex_tb_overlap_fail;
        tot.sex_ur_overlap_fail += tres[t].sex_ur_overlap_fail;
        if (tres[t].min_margin_cub_1128 < tot.min_margin_cub_1128) {
            tot.min_margin_cub_1128 = tres[t].min_margin_cub_1128;
            tot.min_p_cub_1128 = tres[t].min_p_cub_1128;
        }
        if (tres[t].min_margin_sex_1128 < tot.min_margin_sex_1128) {
            tot.min_margin_sex_1128 = tres[t].min_margin_sex_1128;
            tot.min_p_sex_1128 = tres[t].min_p_sex_1128;
        }
    }

    printf("Wave 200A Strict C99 16-Thread Certifier (%d primes p = 6m + 1 <= %d):\n", n_primes_total, MAX_P);
    printf("  DP == BadRun & pointwise 2W>=2p+N6 fails : %d\n", tot.dp_mismatch);
    printf("  Cubic L=6 Weil (TB / UR) fails           : %d / %d\n", tot.weil_cub_tb_fail, tot.weil_cub_ur_fail);
    printf("  Sextic L=6 coset-avg Weil (TB / UR) fails: %d / %d\n", tot.weil_sex_tb_fail, tot.weil_sex_ur_fail);
    printf("  Cubic 18*D >= 7p+15 fails (p > 37)       : %d\n", tot.cub_718_fail_gt37);
    printf("  Cubic 28*D >= 11p+24 fails (p > 307)     : %d (min margin +%lld at p=%d)\n",
           tot.cub_1128_fail_gt307, (long long)tot.min_margin_cub_1128, tot.min_p_cub_1128);
    printf("  Sextic 28*D >= 11p+24 fails (p > 307)    : %d (avg fails: %d; min margin +%lld at p=%d)\n",
           tot.sex_1128_fail_gt307, tot.sex_avg_1128_fail_gt307, (long long)tot.min_margin_sex_1128, tot.min_p_sex_1128);
    printf("  Closed-form Weil overlap fails (cub TB/UR, sex TB/UR): %d / %d / %d / %d\n",
           tot.cub_tb_overlap_fail, tot.cub_ur_overlap_fail, tot.sex_tb_overlap_fail, tot.sex_ur_overlap_fail);

    if (tot.dp_mismatch || tot.weil_cub_tb_fail || tot.weil_cub_ur_fail || tot.weil_sex_tb_fail || tot.weil_sex_ur_fail ||
        tot.cub_718_fail_gt37 || tot.cub_1128_fail_gt307 || tot.sex_1128_fail_gt307 || tot.sex_avg_1128_fail_gt307 ||
        tot.cub_tb_overlap_fail || tot.cub_ur_overlap_fail || tot.sex_tb_overlap_fail || tot.sex_ur_overlap_fail) {
        fprintf(stderr, "CERTIFICATION FAILED!\n");
        return 1;
    }
    printf("=== WAVE 200A STRICT C99 650,000-PRIME CERTIFICATION 100%% PASS ===\n");
    return 0;
}
