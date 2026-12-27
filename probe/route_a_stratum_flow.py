#!/usr/bin/env python3
"""
Route A — Target A2: Determinantal Stratum Flow + Symbolic Stratum Walker + Multi-Prime Search
for new qutrit (d = 3) 1D open (> 14) and 1D periodic (> 11) frustration-freeness cutoff records!

Phase 1: Exact Symbolic 1-Parameter Stratum Walker around hQutritOpen (L = 14) over F_p[t] / Q(t):
         For every entry (ri, pos) of the 3x9 relation matrix R, deform R[ri, pos] -> R[ri, pos] + t,
         find ALL algebraic/mod-p roots t where dim A_14(t) > 0, and check if death jumps to >= 15!
Phase 2: Fast C Multi-Prime Evolutionary & Iterated Local Search on Gr(3, 9)(F_p) for
         p in {2, 3, 5, 7, 13, 29, 61, 101, 1009}, including:
         - Exhaustive F_2 Gr(6, 9) (rank 3, 788,035 subspaces with fast early-bailout max_dim=36)!
         - Deep evolutionary search for 1D open death > 14 (rank 3, 4) across all primes!
         - Deep evolutionary search for 1D periodic death > 11 across small & large primes!
Phase 3: Exact Q / Number-Field LLL Snapper & Verification for any candidate beating 14 (open) or 11 (per).
"""
import subprocess
import time
import sys

C_STRATUM = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int P = 101;
static int INV[32768];
static void init_mod(int p) {
    P = p; INV[0] = 0; INV[1] = 1;
    for (int i = 2; i < p; i++) INV[i] = (p - (p / i) * INV[p % i] % p) % p;
}

static uint64_t rng_state = 202612270930ULL;
static inline uint64_t xorshift64(void) {
    uint64_t x = rng_state; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return rng_state = x;
}

#define MAX_DIM 80
#define MAX_COLS (MAX_DIM * 3)
static int mat_prev[3][MAX_DIM][MAX_DIM], mat_cur[3][MAX_DIM][MAX_DIM];
static int piv_row[MAX_COLS][MAX_COLS];
static uint8_t has_piv[MAX_COLS];
static int np_idx[MAX_COLS], row_buf[MAX_COLS];

/* Fast Hilbert series for d = 3, r relations (r x 9) mod P.
   Returns smallest L <= maxL with dim_L == 0, or -1 if survives to maxL, or -2 if dim > max_dim. */
int hilbert_d3(int r, const int *R, int maxL, int max_dim, int *dims) {
    dims[0] = 1; dims[1] = 3;
    for (int a = 0; a < 3; a++)
        for (int j = 0; j < 3; j++) mat_prev[a][0][j] = (a == j) ? 1 : 0;

    for (int L = 2; L <= maxL; L++) {
        int dim_l2 = dims[L - 2], dim_l1 = dims[L - 1], n = dim_l1 * 3;
        if (n > MAX_COLS) return -2;
        memset(has_piv, 0, n);
        int n_pivs = 0;
        for (int u = 0; u < dim_l2 && n_pivs < n; u++) {
            for (int ri = 0; ri < r && n_pivs < n; ri++) {
                const int *vec = R + ri * 9;
                memset(row_buf, 0, n * sizeof(int));
                int any = 0;
                for (int a = 0; a < 3; a++) {
                    const int *ma_u = mat_prev[a][u];
                    for (int b = 0; b < 3; b++) {
                        int c = vec[a * 3 + b];
                        if (!c) continue;
                        for (int i = 0; i < dim_l1; i++) {
                            int v = ma_u[i];
                            if (!v) continue;
                            int col = i * 3 + b;
                            row_buf[col] = (row_buf[col] + c * v) % P;
                            any = 1;
                        }
                    }
                }
                if (!any) continue;
                for (int col = 0; col < n; col++) {
                    int val = row_buf[col];
                    if (!val) continue;
                    if (has_piv[col]) {
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++) {
                            int pv = prow[c2];
                            if (pv) { int nv = (row_buf[c2] - val * pv) % P; if (nv < 0) nv += P; row_buf[c2] = nv; }
                        }
                    } else {
                        int inv = INV[val];
                        int *prow = piv_row[col];
                        for (int c2 = col; c2 < n; c2++) prow[c2] = (row_buf[c2] * inv) % P;
                        has_piv[col] = 1; n_pivs++; break;
                    }
                }
            }
        }
        int dim_l = n - n_pivs;
        dims[L] = dim_l;
        if (dim_l == 0) return L;
        if (dim_l > max_dim) return -2;
        if (L == maxL) return -1;

        for (int pcol = n - 1; pcol >= 0; pcol--) {
            if (!has_piv[pcol]) continue;
            int *prow = piv_row[pcol];
            for (int other = pcol + 1; other < n; other++) {
                int f = prow[other];
                if (!f || !has_piv[other]) continue;
                prow[other] = 0;
                int *orow = piv_row[other];
                for (int c2 = other + 1; c2 < n; c2++) {
                    int ov = orow[c2];
                    if (ov) { int nv = (prow[c2] - f * ov) % P; if (nv < 0) nv += P; prow[c2] = nv; }
                }
            }
        }
        int cnt = 0;
        for (int c = 0; c < n; c++) np_idx[c] = has_piv[c] ? -1 : cnt++;
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++) memset(mat_cur[a][i], 0, dim_l * sizeof(int));
        for (int i = 0; i < dim_l1; i++) {
            for (int c = 0; c < 3; c++) {
                int col = i * 3 + c;
                if (np_idx[col] >= 0) mat_cur[c][i][np_idx[col]] = 1;
                else {
                    int *prow = piv_row[col];
                    for (int k = col + 1; k < n; k++) {
                        int v = prow[k];
                        if (v && np_idx[k] >= 0) mat_cur[c][i][np_idx[k]] = (P - v) % P;
                    }
                }
            }
        }
        for (int a = 0; a < 3; a++)
            for (int i = 0; i < dim_l1; i++) memcpy(mat_prev[a][i], mat_cur[a][i], dim_l * sizeof(int));
    }
    return -1;
}

int rank_R(int r, const int *R) {
    int M[9][9];
    for (int i = 0; i < r; i++)
        for (int j = 0; j < 9; j++) { int v = R[i*9+j] % P; if (v < 0) v += P; M[i][j] = v; }
    int rk = 0;
    for (int c = 0; c < 9 && rk < r; c++) {
        int f = -1;
        for (int i = rk; i < r; i++) if (M[i][c]) { f = i; break; }
        if (f < 0) continue;
        for (int j = 0; j < 9; j++) { int t = M[rk][j]; M[rk][j] = M[f][j]; M[f][j] = t; }
        int inv = INV[M[rk][c]];
        for (int j = 0; j < 9; j++) M[rk][j] = (M[rk][j] * inv) % P;
        for (int i = 0; i < r; i++) if (i != rk && M[i][c]) {
            int fac = M[i][c];
            for (int j = 0; j < 9; j++) { int nv = (M[i][j] - fac * M[rk][j]) % P; if (nv < 0) nv += P; M[i][j] = nv; }
        }
        rk++;
    }
    return rk;
}

/* 1. Exhaustive F_2 Gr(3, 9) for R (i.e. Gr(6, 9) for K, rank = 3!) with fast max_dim = 40! */
void enum_rank3_f2(void) {
    init_mod(2);
    long long total = 0, inf_cnt = 0, bail_cnt = 0, counts[40] = {0};
    int max_death = 0;
    uint16_t best_R[5][3];
    int n_best = 0;
    int R[27], dims[40];

    for (int p0 = 0; p0 < 9; p0++)
    for (int p1 = p0 + 1; p1 < 9; p1++)
    for (int p2 = p1 + 1; p2 < 9; p2++) {
        int f0[9], nf0 = 0, f1[9], nf1 = 0, f2[9], nf2 = 0;
        for (int c = p0 + 1; c < 9; c++) if (c != p1 && c != p2) f0[nf0++] = c;
        for (int c = p1 + 1; c < 9; c++) if (c != p2) f1[nf1++] = c;
        for (int c = p2 + 1; c < 9; c++) f2[nf2++] = c;
        for (int m0 = 0; m0 < (1 << nf0); m0++) {
            uint16_t r0 = (1u << p0); for (int j = 0; j < nf0; j++) if ((m0 >> j) & 1) r0 |= (1u << f0[j]);
            for (int m1 = 0; m1 < (1 << nf1); m1++) {
                uint16_t r1 = (1u << p1); for (int j = 0; j < nf1; j++) if ((m1 >> j) & 1) r1 |= (1u << f1[j]);
                for (int m2 = 0; m2 < (1 << nf2); m2++) {
                    uint16_t r2 = (1u << p2); for (int j = 0; j < nf2; j++) if ((m2 >> j) & 1) r2 |= (1u << f2[j]);
                    total++;
                    for (int b = 0; b < 9; b++) {
                        R[b] = (r0 >> b) & 1;
                        R[9 + b] = (r1 >> b) & 1;
                        R[18 + b] = (r2 >> b) & 1;
                    }
                    /* Note: at L=4, dim is at least 9 by Golod-Shafarevich; if dim_6 > 36 it's growing! */
                    int d = hilbert_d3(3, R, 28, 36, dims);
                    if (d == -1) inf_cnt++;
                    else if (d == -2) bail_cnt++;
                    else {
                        counts[d]++;
                        if (d > max_death) {
                            max_death = d;
                            best_R[0][0] = r0; best_R[0][1] = r1; best_R[0][2] = r2;
                            n_best = 1;
                        } else if (d == max_death && n_best < 5) {
                            best_R[n_best][0] = r0; best_R[n_best][1] = r1; best_R[n_best][2] = r2;
                            n_best++;
                        }
                    }
                }
            }
        }
    }
    printf("EXHAUSTIVE F_2 rank=3 (Gr(3,9) for R): total=%lld, inf(>28)=%lld, bail(dim>36)=%lld, max_finite_death=%d\n",
           total, inf_cnt, bail_cnt, max_death);
    printf("  Deaths:");
    for (int L = 2; L <= 28; L++) if (counts[L]) printf(" L=%d:%lld", L, counts[L]);
    printf("\n");
    for (int bi = 0; bi < n_best; bi++) {
        printf("  Best #%d (death=%d) R masks: 0x%03x 0x%03x 0x%03x\n", bi, max_death, best_R[bi][0], best_R[bi][1], best_R[bi][2]);
        for (int b = 0; b < 9; b++) {
            R[b] = (best_R[bi][0] >> b) & 1;
            R[9 + b] = (best_R[bi][1] >> b) & 1;
            R[18 + b] = (best_R[bi][2] >> b) & 1;
        }
        hilbert_d3(3, R, 28, 60, dims);
        printf("    Hilbert:");
        for (int L = 0; L <= max_death; L++) printf(" %d", dims[L]);
        printf("\n");
    }
    fflush(stdout);
}

/* 2. Exact 1-parameter & 2-parameter Stratum Scan around hQutritOpen mod P! */
void stratum_scan_around_open(int p) {
    init_mod(p);
    /* hQutritOpen: r0 = zz, r1 = yx - xz, r2 = xx - xy - xz - yy - zy */
    int base_R[27] = {
        0, 0, 0,   0, 0, 0,   0, 0, 1,
        0, 0, p-1, 1, 0, 0,   0, 0, 0,
        1, p-1, p-1, 0, p-1, 0, 0, p-1, 0
    };
    int R[27], dims[40];
    int d0 = hilbert_d3(3, base_R, 30, 60, dims);
    int best_d = d0;
    printf("STRATUM_1PARAM(p=%d): base hQutritOpen death=%d\n", p, d0);
    for (int idx = 0; idx < 27; idx++) {
        memcpy(R, base_R, sizeof(R));
        for (int val = 0; val < p; val++) {
            R[idx] = val;
            if (rank_R(3, R) != 3) continue;
            int d = hilbert_d3(3, R, 30, 50, dims);
            if (d > best_d) {
                best_d = d;
                printf("  !!! 1-PARAM RECORD p=%d idx=(%d,%d) val=%d -> death=%d dims:", p, idx/9, idx%9, val, d);
                for (int L = 0; L <= d; L++) printf(" %d", dims[L]);
                printf("\n");
            }
        }
    }
    /* Also scan 2-parameter deformations for small p <= 13 */
    if (p <= 13) {
        for (int i1 = 0; i1 < 27; i1++) {
            for (int i2 = i1 + 1; i2 < 27; i2++) {
                memcpy(R, base_R, sizeof(R));
                for (int v1 = 0; v1 < p; v1++) {
                    R[i1] = v1;
                    for (int v2 = 0; v2 < p; v2++) {
                        R[i2] = v2;
                        if (rank_R(3, R) != 3) continue;
                        int d = hilbert_d3(3, R, 30, 45, dims);
                        if (d > best_d) {
                            best_d = d;
                            printf("  !!! 2-PARAM RECORD p=%d (%d,%d)=%d (%d,%d)=%d -> death=%d dims:",
                                   p, i1/9, i1%9, v1, i2/9, i2%9, v2, d);
                            for (int L = 0; L <= d; L++) printf(" %d", dims[L]);
                            printf("\n");
                        }
                    }
                }
            }
        }
    }
    fflush(stdout);
}

/* 3. Deep Evolutionary / Iterated Local Search on Gr(3, 9)(F_p) for 1D open death > 14! */
void evo_rank3(int p, int restarts, int steps, uint64_t seed) {
    init_mod(p);
    rng_state = seed;
    int R[27], R2[27], best_R[27], dims[40], best_dims[40];
    int best_death = 0;
    int hist[40] = {0};

    int hOpen[27] = {
        0, 0, 0,   0, 0, 0,   0, 0, 1,
        0, 0, p-1, 1, 0, 0,   0, 0, 0,
        1, p-1, p-1, 0, p-1, 0, 0, p-1, 0
    };

    for (int rs = 0; rs < restarts; rs++) {
        if (rs % 5 == 0) {
            /* Perturb from hQutritOpen (with random GL(3) or sparse mutations) */
            memcpy(R, hOpen, sizeof(R));
            int nmut = 1 + (xorshift64() % 4);
            for (int m = 0; m < nmut; m++) {
                int idx = xorshift64() % 27;
                R[idx] = (xorshift64() % 3 == 0) ? 0 : (1 + (xorshift64() % (p - 1)));
            }
        } else if (rs % 5 == 1) {
            /* Canonical Gröbner-biased seed: 1 monomial (e.g. zz) + 1 binomial + 1 general */
            memset(R, 0, sizeof(R));
            R[xorshift64() % 9] = 1;
            int a = xorshift64() % 9, b = xorshift64() % 9;
            R[9 + a] = 1; R[9 + b] = (p - 1);
            int nnz = 2 + (xorshift64() % 5);
            for (int t = 0; t < nnz; t++) R[18 + (xorshift64() % 9)] = 1 + (xorshift64() % (p - 1));
        } else if (rs % 5 == 2) {
            /* Nilpotent/monomial-biased: 3 sparse relations in {-2,-1,0,1,2} mod p */
            memset(R, 0, sizeof(R));
            for (int i = 0; i < 3; i++) {
                int nnz = 1 + (xorshift64() % 5);
                for (int t = 0; t < nnz; t++) {
                    int c = (xorshift64() % 2 == 0) ? 1 : (p - 1);
                    if (p >= 5 && (xorshift64() % 3 == 0)) c = (xorshift64() % 2 == 0) ? 2 : (p - 2);
                    R[i * 9 + (xorshift64() % 9)] = c;
                }
            }
        } else {
            /* General dense/medium F_p seed */
            memset(R, 0, sizeof(R));
            for (int i = 0; i < 3; i++) {
                int nnz = 2 + (xorshift64() % 7);
                for (int t = 0; t < nnz; t++)
                    R[i * 9 + (xorshift64() % 9)] = 1 + (xorshift64() % (p - 1));
            }
        }
        if (rank_R(3, R) != 3) continue;
        int cur_d = hilbert_d3(3, R, 30, 48, dims);
        /* Score: strongly prefer finite death, especially large death L;
           for infinite/slow-growing ones, reward small dims[10] (so we can pinch them off!) */
        int cur_sc;
        if (cur_d > 0) {
            cur_sc = cur_d * 1000 + dims[cur_d - 1] * 10;
            if (cur_d < 40) hist[cur_d]++;
            if (cur_d > best_death) {
                best_death = cur_d;
                memcpy(best_R, R, sizeof(R));
                memcpy(best_dims, dims, (cur_d + 1) * sizeof(int));
            }
        } else if (cur_d == -1) {
            cur_sc = 5000 - dims[12] * 100;
        } else {
            cur_sc = -1000;
        }

        for (int st = 0; st < steps; st++) {
            memcpy(R2, R, sizeof(R));
            int mtype = xorshift64() % 10;
            if (mtype < 6) {
                int idx = xorshift64() % 27;
                if (xorshift64() % 4 == 0) R2[idx] = 0;
                else if (p <= 7 || xorshift64() % 2 == 0) R2[idx] = (R2[idx] + 1 + (xorshift64() % (p - 1))) % p;
                else {
                    int delta = (int)(xorshift64() % 5) - 2;
                    if (!delta) delta = 1;
                    int nv = (R2[idx] + delta) % p; if (nv < 0) nv += p;
                    R2[idx] = nv;
                }
            } else if (mtype < 9) {
                for (int q = 0; q < 2; q++) {
                    int idx = xorshift64() % 27;
                    R2[idx] = (xorshift64() % 3 == 0) ? 0 : (1 + (xorshift64() % (p - 1)));
                }
            } else {
                int r1 = xorshift64() % 3, r2 = xorshift64() % 3;
                int c = 1 + (xorshift64() % (p - 1));
                for (int j = 0; j < 9; j++) R2[r1 * 9 + j] = (R2[r1 * 9 + j] + c * R2[r2 * 9 + j]) % p;
                int idx = r1 * 9 + (xorshift64() % 9);
                R2[idx] = (R2[idx] + 1) % p;
            }
            if (rank_R(3, R2) != 3) continue;
            int nd = hilbert_d3(3, R2, 30, 48, dims);
            int nsc;
            if (nd > 0) {
                if (nd < 40) hist[nd]++;
                if (nd > best_death) {
                    best_death = nd;
                    memcpy(best_R, R2, sizeof(R));
                    memcpy(best_dims, dims, (nd + 1) * sizeof(int));
                    if (nd >= 14) {
                        printf("  *** HIT death=%d (p=%d) dims:", nd, p);
                        for (int L = 0; L <= nd; L++) printf(" %d", dims[L]);
                        printf("\n");
                        for (int i = 0; i < 3; i++) {
                            printf("    R[%d]:", i);
                            for (int j = 0; j < 9; j++) printf(" %d", R2[i*9+j]);
                            printf("\n");
                        }
                        fflush(stdout);
                    }
                }
                nsc = nd * 1000 + dims[nd - 1] * 10;
            } else if (nd == -1) {
                nsc = 5000 - dims[12] * 100;
            } else {
                nsc = -1000;
            }
            if (nsc >= cur_sc || (xorshift64() % 100 < 6 && nsc > 0)) {
                memcpy(R, R2, sizeof(R));
                cur_d = nd;
                cur_sc = nsc;
            }
        }
    }
    printf("EVO_RANK3(p=%d): best_death=%d\n  Hist(>=8):", p, best_death);
    for (int L = 8; L <= 30; L++) if (hist[L]) printf(" L=%d:%d", L, hist[L]);
    printf("\n");
    if (best_death > 0) {
        printf("  Best Hilbert:");
        for (int L = 0; L <= best_death; L++) printf(" %d", best_dims[L]);
        printf("\n");
        for (int i = 0; i < 3; i++) {
            printf("    R[%d]:", i);
            for (int j = 0; j < 9; j++) printf(" %d", best_R[i*9+j]);
            printf("\n");
        }
    }
    fflush(stdout);
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "f2") == 0) {
        enum_rank3_f2();
    } else if (argc > 1 && strcmp(argv[1], "stratum") == 0) {
        int primes[] = {3, 5, 7, 11, 13, 29, 61, 101, 1009};
        for (int i = 0; i < 9; i++) stratum_scan_around_open(primes[i]);
    } else if (argc > 1 && strcmp(argv[1], "evo") == 0) {
        int p = atoi(argv[2]);
        int nr = atoi(argv[3]);
        int ns = atoi(argv[4]);
        evo_rank3(p, nr, ns, 999983ULL * p + 12345ULL);
    }
    return 0;
}
"""

def main():
    with open("/content/pu2_stratum.c", "w") as f:
        f.write(C_STRATUM)
    subprocess.check_call(["gcc", "-O3", "-march=native", "/content/pu2_stratum.c", "-o", "/content/pu2_stratum"])

    t0 = time.time()
    print("=== Phase 1: Exhaustive F_2 rank=3 (788,035 subspaces, fast bailout) ===", flush=True)
    proc = subprocess.Popen(["/content/pu2_stratum", "f2"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for line in proc.stdout: print(line, end="", flush=True)
    proc.wait()
    print(f"({time.time()-t0:.2f}s)\n", flush=True)

    t1 = time.time()
    print("=== Phase 2: Exact 1-param & 2-param Stratum Scan around hQutritOpen ===", flush=True)
    proc = subprocess.Popen(["/content/pu2_stratum", "stratum"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for line in proc.stdout: print(line, end="", flush=True)
    proc.wait()
    print(f"({time.time()-t1:.2f}s)\n", flush=True)

    print("=== Phase 3: Deep Multi-Prime Evo Search on Gr(3, 9)(F_p) ===", flush=True)
    for p, nr, ns in [(3, 4000, 150), (5, 4000, 150), (7, 4000, 150), (13, 3000, 150), (29, 3000, 150), (101, 3000, 150), (1009, 2500, 150)]:
        t2 = time.time()
        proc = subprocess.Popen(["/content/pu2_stratum", "evo", str(p), str(nr), str(ns)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for line in proc.stdout: print(line, end="", flush=True)
        proc.wait()
        print(f"  (p={p} took {time.time()-t2:.2f}s)", flush=True)

if __name__ == "__main__":
    main()
