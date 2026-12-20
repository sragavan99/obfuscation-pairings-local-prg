# Scripts that recompute the numbers in the paper

These scripts recompute the numbers that the paper *Indistinguishability Obfuscation from Bilinear
Maps and Local Pseudorandomness* obtains by calculation. They cover the constants and exponents of
the parameter choices, the numeric bounds and counts in the statements and proofs, the order bounds
of the encodings, the constants of the remark on concrete costs (Remark 11.12), and the worked
example of Section 2.3. Places refer to the numbering of the paper: sections, statements, figures
and equations.

## How to run

```
python3 check_all.py
```

This runs every `check_*.py` script in this folder and exits with status 0 if all pass. Each script
can also be run alone, for example `python3 check_schedule.py`. The scripts need Python 3.8 or
later and only its standard library. All of them together take well under a minute.

The `.out` file next to each script is its output, saved when the paper was released.

Each script prints one line per check: `PASS` or `FAIL`, the place in the paper, the claim as the
paper prints it, and the computed value. The last line gives the number of checks and of failures.
A script exits with status 1 if any check fails.

## How the checks are exact

- Integers and fractions are exact (`int`, `fractions.Fraction`).
- A logarithm is enclosed between two fractions by an integer series with a proved error bound, or
  replaced by a comparison of integer powers. So a printed decimal such as 219.39 is confirmed for
  every value in the enclosure.
- A bound with a fractional power, such as |E| <= 2B^(2-1/128), is compared after raising both
  sides to an integer power.
- A claim for all values of a parameter is checked as a polynomial identity (by comparing
  coefficients), as a polynomial inequality for t >= t0 (all coefficients of p(t0 + s) are
  nonnegative), or on a stated finite range. The printed line says which.
- A few analytic facts about e^x are spot checks at 70 or more decimal digits; the printed line says so.

## The scripts

| Script | What it checks |
|---|---|
| `check_overview.py` | Section 2.3: the worked example, Figure 2, the rough count; its consequence in Section 13 |
| `check_schedule.py` | The construction's schedule (Definition 6.21, Lemmas 6.22 and 6.23) and the numbers derived from it in Sections 1.1, 2.3, 6.8 and 13 and in Remark 11.12 |
| `check_partition.py` | Lemma 6.8 and Lemma 6.9: constants, and the partition rebuilt on small grids |
| `check_warmup_schedule.py` | Section 6.7: Lemma 6.19 and Corollary 6.20 |
| `check_list_total.py` | Section 2.4 (digits) and Lemmas 6.24 to 6.28: the constants 39.5, 249, 1.0055, 1.039 and K_k |
| `check_formula_order.py` | Lemma 5.15 (the depth D_*) and Lemma 9.6 (the order bound and the exponents) |
| `check_preliminaries.py` | Sections 3 and 4 |
| `check_network_and_garbling.py` | Section 5 except Lemma 5.15: the network of Theorem 5.3, built for small M, and the counts of the garbled circuit and of the encoding |
| `check_fe_counts.py` | Sections 8 and 10, and Section 9 except Lemma 9.6 |
| `check_main_proof.py` | Section 11 except Remark 11.12 |
| `check_lfn_instance.py` | Section 12 |

## The numbers checked

Every row below is checked by the script named in it. "Proof" means the proof of the statement.

### Sections 1, 2 and 13

| Place | Number | Script |
|---|---|---|
| Section 1.1, "Concrete costs" | delta < 2^-223 for d = 5 and tau in (1/2, 1] | `check_schedule.py` |
| Section 1.1, "Concrete costs" | lambda_dir has 178 bits | `check_schedule.py` |
| Section 2.3, "A worked example" | one row group; Sigma_M; the first display for S(1,1); the cross terms are cells (2,2), (3,3), (4,4); the round-2 row groups; M' and M'' are matchings; Sigma_M' and Sigma_M''; the final display; six stored numbers; zeta_1, zeta_2, zeta_3; lists of a single seed | `check_overview.py` |
| Figure 2 | four cells in distinct rows and columns; twelve cross pairs, as drawn | `check_overview.py` |
| Section 2.3, "The count, in rough terms" | exponents gamma, 2 gamma, 4 gamma, ...; final lists of length M^(2^(k-1) gamma) | `check_overview.py` |
| Section 2.3, "The length" | about the 64th root (43rd at the last step); exponents triple; log(alpha/gamma) ~ 7 + 7.585(k-2), about 219 for d = 5; k = 6d = 30 | `check_schedule.py` |
| Section 2.4, "Levels" | two digits in base D = 2^e, D about the square root of the matching size | `check_list_total.py` |
| Section 13, "Concrete parameters" | log(alpha/gamma) ~ 219.39; delta < 2^-223; 7.585 ~ log(64*3); the factors 64 and 3 | `check_schedule.py` |
| Section 13, "Concrete parameters" | gamma <= 2^(1-k) from the rough count | `check_overview.py` |

### Sections 3 and 4

| Place | Number | Script |
|---|---|---|
| Theorem 3.11 and proof | lev(0) = lev(1) = 0; A_n, B_n, 2A_n = lev(n), B_n <= lev(n); e_n = (n-1)(n+4)/2; n^2 - e_n = (n^2-3n+4)/2; n^2 - 5n + 8 > 0; log(n-1) <= n-2; lev(n) <= 2^(n^2) | `check_preliminaries.py` |
| Remark 3.14 | 2^(N_T+1) - 1 strings; 1/j_p <= 1/6 < 1/3 | `check_preliminaries.py` |
| Remark 3.15 | 1/p^2 and 1/p + 1/p^2; 1/p^2 and 3/p; (3p-2)/p^3 and 3/p; 2 ceil(C_p kappa) + 10 bits and 1/(32p); losses 2/p and 4/p | `check_preliminaries.py` |
| Lemma 3.16, proof | p^-3 + p^-2 and p^-3 + p^-2 + p^-1; 3w elements, 9w exponentiations | `check_preliminaries.py` |
| Lemma 3.18, proof | p >= 2^(2W) >= (2M+2)^2 > 4M | `check_preliminaries.py` |
| Lemma 3.19, proof | p/2^(l_p) bound on the distance from uniform | `check_preliminaries.py` |
| Section 3.5, after Definition 3.20 | 3n_1 + 3n_2 + 3 group elements | `check_preliminaries.py` |
| Lemma 3.23 and proof | 2^(-2l) separation; k < 2^(2l); 5/(p_min - 1) | `check_preliminaries.py` |
| Section 4.1 and Lemma 4.6 | A tau > 8; m + 2 <= 2r^A; ceil(log(m+2)) <= (A+3)(1 + log r); 3 + 2e_0 > 1.45 e_0 > e_0/ln 2; the conclusions at Y_0 >= 32 | `check_preliminaries.py` |

### Section 5, and Lemma 9.6

| Place | Number | Script |
|---|---|---|
| Section 5.1, after Lemma 5.1 | sum_{v<=h} (1-theta)^(v-1) = (1-(1-theta)^h)/theta <= min{h, 1/theta} | `check_network_and_garbling.py` |
| Definition 5.2 | the n_trk = 1 + 4b_M tracks | `check_network_and_garbling.py` |
| Theorem 5.3 (A1) to (A5) and (D); Lemma 5.4 | at most 6 predecessors and 6 successors; uses in {0, ..., 5}; the order of keys; n_trk M^2 wires; (18b_M - 12)M^2 candidate edges = 4M^2 + 2b_M M^2 + 16(b_M - 1)M^2; 1 + b_M offsets; on the network built for M = 2, 4, 8, 16, 32 | `check_network_and_garbling.py` |
| Theorem 5.3 (C), proof | dem(C) <= 6tau_f + 2 <= 9tau_f + 2 <= 16tau_f | `check_network_and_garbling.py` |
| Lemma 5.5 | dem(C) nodes; dem(w) free out-ports | `check_network_and_garbling.py` |
| Lemma 5.7 and proof | 4 sqrt(tau_f) <= M <= 2^(b+3) Y^(4jbar(b+1)) sqrt(tau_f); M <= Y^H; M <= floor(n_G^(1+tau)); M n_G <= M^(2-gamma) <= 2^(2b+6) Y^(8jbar(b+1)) tau_f^(1-1/J_0) | `check_network_and_garbling.py` |
| Lemma 5.9, proof | the offset identity for positions iM + j | `check_network_and_garbling.py` |
| Definition 5.10 | w_B = 6 * 32 * l_m = 192 l_m; num < 32; 64 l_m rows; A_m = n_trk(65 l_m + 1) | `check_network_and_garbling.py` |
| Lemma 5.13 and proof | 1 + 12 * 2^(2l_p) <= 2^(2l_p + 4); 2l_p + 4 <= L_omega; y < (h+1) 2^(L_omega) <= 2^(L_y) | `check_network_and_garbling.py` |
| Definition 5.14 | J_loc = (1 + b_M) n_trk (4l_p + 1) + A_m L_omega | `check_network_and_garbling.py` |
| Lemma 5.15, proof | 64 = 2^6 conjunctions; selections of depth below 256; depth 16 per round of the three-to-two adder; n'' - floor(n''/3) - 2 <= (2/3)(n'' - 2); 4(1 + ceil(log Z_len)) rounds; depth 64(1 + ceil(log Z_len)) for the last addition; 256 + 128(1 + ceil(log Z_len)) = D_*; n_s = 12 l_p + h + 1 <= Z_len | `check_formula_order.py` |
| Lemma 5.15 | D_* = 384 + 128 ceil(log Z_len); s_0 = 2^(D_*+1) | `check_formula_order.py` |
| After Definition 5.19, Lemma 5.20, Lemma 5.21 and proof | at most six output-matrix bits per emitted bit; J'h^3 terms; J'(h^3 - (h-1)^3) with a given share; 2J'(h^3 - (h-1)^3) - 1 edges; (l-1)(l-2)/2 + l - 2 < l^2 | `check_network_and_garbling.py` |
| Lemma 9.6 and proof | E_l = 2^9 j_p; D_* <= 512 + 128 log Z_len; l <= 4 * 2^512 Z_len^128 = 2^514 Z_len^128; the exponents 4j_p, 8j_p, 4j_p + 1, 8j_p + 1; t_0 = O_H(Y^(4E_l + 16j_p + 17)); d_h <= 3h^2; n_trk = 1 + 8 log M; w_B = 192 l_m | `check_formula_order.py` |

### Section 6

| Place | Number | Script |
|---|---|---|
| Lemma 6.8 and proof | eps = 1/16, band [7s_B/16, 9s_B/16], exponent 1/128; e^-1 < 1/2; 3q/4 <= 27s_B/64 < 7s_B/16; (3(4/3)^4)^2 <= 2^7; sum_{j<q/4} C(q,j) <= 2^(7q/8); 2^(-q/8) <= 2^(-7s_B/128); B^(2-7/128); eps = 5/64, 27/64, 25/2048; ln 2 < 25/32; e^(-25/2048) <= 2^(-1/64) | `check_partition.py` |
| Lemma 6.8, (P1) to (P3) and (P5) | the bounds 2B^(2-1/128), B^(2-7/128) + B^2/r, (r-1)B^2 and B^(2-1/64), on the partition built for B = 2^1, ..., 2^8 | `check_partition.py` |
| Lemma 6.9 | sum of list lengths = sum |M|(|M|-1) | `check_partition.py` |
| Lemma 6.19 and proof | sum beta < (alpha/16)(512/511) < alpha/4; alpha - beta_{<k} > 3alpha/4; B_{nu+1} <= 2B_nu^(1/128); rho_{<nu} = (rho_nu - rho_1)/3; rho_nu <= beta_nu/1024, B_nu >= r_nu^1024; rho_1 = alpha 2^(-11k-3); gamma = alpha 2^(-11k-4) | `check_warmup_schedule.py` |
| Corollary 6.20 and proof | r - 1 + 4 <= 4r; 2 * 4^(nu-1) M^(2+rho_{<nu}); 10 M^(-rho_nu); 20 * 4^(nu-1); 4^k; beta_k/3072; (8 * 4^k + 3k - 17)/3 <= k + 3 * 4^k; 1 + 3k; 3M^(2-gamma) at k = 1; A_{k,alpha} = 4k + 24 * 10^k; 2 * 4^k M^3 | `check_warmup_schedule.py` |
| Section 6.8, opening | each grid side about the 64th root of the previous one, the 43rd at the last step | `check_schedule.py` |
| Section 6.8, after Definition 6.21 | log u_{<=k} about 37.35 at k = 6 and about 219.39 at k = 30 | `check_schedule.py` |
| Lemma 6.22 | u_{nu+1} >= 3^nu, u_nu >= 128 * 3^(nu-1), u_nu >= (64/3) u_{nu+1}, rho_nu <= beta_nu/64, gamma_nu = 3^(nu-1) gamma, 6gamma_nu <= 7beta_nu/128 - rho_nu/2, 3gamma_nu <= alpha - beta_{<nu+1} | `check_schedule.py` |
| Lemma 6.23 and proof | u_{<=8} = 6 480 029 755 539 211; theta_dir = 12 u_{<=k}/3^7; lambda_dir = 35 555 718 823 260 (k = 8, alpha = 1/3); the test Direct <=> log M <= lambda_dir on small cases | `check_schedule.py` |
| Section 6.8, after Lemma 6.23 | about 3.6 * 10^13 at k = 8 | `check_schedule.py` |
| Section 6.8, before Lemma 6.24 | n_pay = l_2 + 2l_1 + 3 | `check_list_total.py` |
| Lemma 6.24 and proof | D >= 2; D^2 <= 4r_nu; e <= ceil(log(2M+2)) | `check_list_total.py` |
| Lemma 6.25 and proof | W(S) <= 16 A_M r_nu; 1 + 2^(1/64) < 8; the exponent gamma(3^(nu-1) - 1) | `check_list_total.py` |
| Lemma 6.27, proof | 39.5 = 1 + 32 + 1/2 + 6; 4|G| + 2|M_nu| <= 6Z_S; 2e_S Z_S <= (1/2) L_S D_S Z_S | `check_list_total.py` |
| Lemma 6.28 and proof | 2^(1/128) <= 1.0055; 2^(7/128) <= 1.039; 4 + 2 + 2^(1+1/128) + 39.5(2^(1+7/128) + 4) < 249; 8 at round k; the factors 2 and 16; k^2 + 250k - 243; K_k = 2k^2 + 500k - 486 <= 2k(k+250); K_k - 2k > 0 | `check_list_total.py` |

### Sections 8 to 11

| Place | Number | Script |
|---|---|---|
| Section 8.1, after Definition 8.1 | r < 4^e = D^2 <= 4r | `check_fe_counts.py` |
| Section 8.2, after Definition 8.3 | 6D + 6 exponentiations per private sum | `check_fe_counts.py` |
| Lemma 8.4 and proof | 4LD^2 invocations; 2eZ shift bits, 3Z masks, LD(4|G| + 2|M_nu|) field elements; 2 + 8LDZ + 4LDZ + 2 n_pay DZ = 12LDZ + (L-1)DZ + 2 <= 13LDZ <= 32LDZ; 2LD^2 Z key columns | `check_fe_counts.py` |
| Lemma 8.5, proof | 0 <= D(i xor xi_1) + (j xor xi_2) <= D^2 - 1; |Delta| < D^2; one guess with flag zero | `check_fe_counts.py` |
| Definition 9.2 | 3 <= M^2 | `check_fe_counts.py` |
| Lemma 9.5 | the numbers of group elements of a public key and a ciphertext per level | `check_fe_counts.py` |
| After Definition 9.3 | (k+1) + 2k(k+1) <= 4(k+1)^2 | `check_fe_counts.py` |
| Lemma 9.7, proof | 6D + 6 <= 9D; ceil(log(n_G + 2)) <= (3 + H)Y | `check_fe_counts.py` |
| Definition 9.8, Theorem 9.9 and proof | the constants 33, 35 and 36 in Ybar_0 = 2(Y_0 + 36 + k + jbar + b); 2^(2b+6); the displayed bound of Theorem 9.9, on exact small instances | `check_fe_counts.py` |
| Theorem 9.10, proof | 4(...) + 1 <= 5(...); sizes 2 and 3 of unary and binary gates | `check_fe_counts.py` |
| Lemma 10.2, proof | probabilities below 2/p and 1/p^2; (2|G| + |M_nu|)D/p | `check_fe_counts.py` |
| Lemma 10.5, proof | rho/2^(L_omega); 2^(2l_p + 4 - L_omega) <= 2^(-2W^4) | `check_fe_counts.py` |
| Lemma 10.7 and proof | 2W^(4j_p) >= 2W^4 + 2; 5/(p_min - 1) <= 3 * 2^(-2W^4); 2^12; ((6 + 2K)F + 2K) <= 32(1 + K)(1 + F); 4, 11 and 14 gates; 11h L_y; 2L_y + 2 group operations; < l^2 fair bits and < 3l^2 gates; the size bound with 2^6 | `check_fe_counts.py` |
| Before Remark 10.8, and Remark 10.8 | (1-theta)^(Y^5) <= 2^(-Y^4); A cbar > 8; log q_FE(Y) <= Y^2; 2^(Y^4); 2K + 1 + 32(1+K)(1+F) <= 64S^2; 2^(2Y^2 - Y^4) <= 2^(-Y) for Y >= 32 | `check_fe_counts.py` |
| Section 11.1 and Lemma 11.9, proof | at most 2 ceil(n'/(h q(m))) - 1 internal nodes | `check_main_proof.py` |
| Definition 11.5 | 9s_i + 2 + 2i <= 16s_i <= M_i^2; M_i^2 < 64s_i; L_i = 64(1 + 4b_M) M_i^2 | `check_main_proof.py` |
| Lemma 11.6, proof, and the text after it | 2 lambda~ + i + 3; (i + 2 + 7(2 lambda~ + i + 3)^(A_*)); s_i <= s Phi_pad(w)^(2/delta); 2w^5 >= Y_0 | `check_main_proof.py` |
| Lemma 11.7 and proof | m^(cbar) >= w^40; m_oplus >= w^(5A) | `check_main_proof.py` |
| Theorem 11.8 (a), proof; text after Theorem 11.8; Lemma 11.9, proof | w <= lambda + 2s + w_0; q_L; q_cnt with 32(1+K)(1+F); 2W_i^4 >= 2w^64 | `check_main_proof.py` |
| Corollary 11.10 and proof | 2^w + w^(K_1) <= 2^(w+1) <= 2^(w^40); (1-theta)^(w^5) <= 2^(-w^4); 2^(2 - w^4); K_1 log w <= w^2; 2w^2 + w + 2 <= w^4; the threshold max{lambda_0, 16, 2 ceil(log K_2), 16a'^2} | `check_main_proof.py` |
| After Corollary 11.11 | r 2^(-w^40) <= 2^(-w^40/2) <= 2^(-w^4) | `check_main_proof.py` |

### Remark 11.12

| Place | Number | Script |
|---|---|---|
| Remark 11.12 | k = 30, b = 3, alpha = 1/4 for d = 5, tau in (1/2, 1] | `check_schedule.py` |
| Remark 11.12 | log(alpha/gamma) ~ 219.39; gamma ~ 2^-221.39; delta = gamma/4 < 2^-223; log(alpha/gamma) ~ 7 + 7.585(k-2) | `check_schedule.py` |
| Remark 11.12 | lambda_dir has 178 bits | `check_schedule.py` |
| Remark 11.12 | 4E_l = 2^11 j_p; H >= 4E_*/gamma > 2^236 | `check_schedule.py` |

### Section 12

| Place | Number | Script |
|---|---|---|
| Lemma 12.2 and proof | sum_{v<=d'} C(N,v) <= (N+1)^d'; 2N(N+1)^d' + 2^d' evaluations | `check_lfn_instance.py` |
| Lemma 12.3, proof | exp(-x) <= 2^-x | `check_lfn_instance.py` |
| Remark 12.7 | min(1/2, K(K-1)/(4N^d')); (1-2eta)^2/2 and (1+(1-2eta)^2)/2; 2^-d'; d'^2/N; K^2 d'^2/(mu_0 N); (1/K + d'^2/(mu_0 N)) 2^(2d')/(1-2eta)^2 | `check_lfn_instance.py` |
| Section 12.2, the construction | A_L beta >= 13, A_L rho >= 2, A_L >= 14; the threshold 2^((2A_L+3)(A_L+1)); z^(A_L-2) bins; A_L! z^(8A_L); 4A_L r bits | `check_lfn_instance.py` |
| Lemma 12.8 and proof | m < 2^(A_L+1) N^2; floor(m^(1+tau)) <= Z <= K(N); z^2 >= 48A_L + 12; 13A_L r <= z; (A_L+1)(1+tau) = A_L + 3/2; 1 + 2A_L < 2^(2A_L+3); 8r^2 <= 4^r; 64 * 16^(A_L) >= 64(1 + 15A_L) >= 48A_L + 12; 13A_L r <= 13r(r-3)/2 <= 2^r; 351 <= 512; r^2 - 5r + 2 >= 0; r >= 31 | `check_lfn_instance.py` |
| Lemma 12.9 and proof | n_gt; 3n_gt <= 13A_L r z^(A_L) <= z^(A_L+1); (17/3)m + 2; (log 3)^4 > 6; 6m | `check_lfn_instance.py` |
| Lemma 12.10, proof | the transforms 1 - 2|t|/z^4 and exp(-2v|t|/z^4) | `check_lfn_instance.py` |
| Lemma 12.11 and proof | e^(1/2) < 2; 2A_L z^(-4A_L); 4z^(-8(A_L+1)); e^(2z^-8) <= 2; the bound on (1+2Delta)^(z^(A_L-2)); z^-13 <= z^-12/2 <= eta_1 < 1/2 | `check_lfn_instance.py` |
| Lemma 12.12 | e^(1/2) mu eps <= 2 mu eps | `check_lfn_instance.py` |
| Lemma 12.13, proof | the onset of m; N^(c_L) >= 2m^(c_S) | `check_lfn_instance.py` |
| Corollary 12.14, proof | m >= w^(5A) >= 2^((2A_L+3)(A_L+1)) | `check_lfn_instance.py` |
| Corollary 12.15, proof | (log 3)^3 > 3; 3m; 4m | `check_lfn_instance.py` |
| Lemma 12.16 and proof | 24N d'(ceil(log N) + 1) + 2^(d'+1) + 9 <= 64(N d'(ceil(log N) + 1) + 2^d') | `check_lfn_instance.py` |
| Corollary 12.17, proof | (1 - 2^-N)/C(N,d'); (1 - 2^-N)^K >= 1 - K 2^-N | `check_lfn_instance.py` |
| Remark 12.18 | d + 2A_L >= d + 28; 1/(2(A_L+1)) <= 1/30 | `check_lfn_instance.py` |

## Numbers not checked by script

- **Constants the paper does not compute.** The onsets lambda_0 and lambda_Q of Corollaries 11.10
  and 11.11, the constants E_1 and C_H of Lemma 9.7, and the polynomials q_FE, q_BV, q_cmp and q_SP
  are bounded only existentially (Remark 11.12 says so). Remark 11.12 gives a lower bound on E_1,
  which is checked.
- **Asymptotic statements.** Bounds written with O(.), O_H(.), poly(.) or "for all large m" contain
  no explicit number. Lemma 9.6 is the exception: its exponents are checked.
- **Symbolic steps.** Some steps manipulate expressions in free parameters and introduce no
  computed constant. Examples are the displays of Section 2.2, the length 2(Mm + 1) and
  Mm^2 = M^(3-2alpha) in Section 2.3, the encryption cost in equation (9) of Section 2.4, and the
  floor and exponent manipulations of Lemmas 6.2, 6.4, 6.10, 6.11, 6.17, 6.18 and 6.26, Theorem 6.12
  and Corollary 6.29. The constants in these steps (such as 2^(1+1/128) and 2^(1+7/128) + 4 in
  Lemma 6.18) come from Lemma 6.2(a), a property of the floor function, and from Lemma 6.8,
  which is checked.
- **Cited numbers.** Numbers taken from other papers are not recomputed: the hop counts of the
  hybrid chain behind Theorem 3.11 (the bound lev(n) <= 2^(n^2) that the paper derives from them is
  checked), the locality bound five for local PRGs with polynomial stretch, the stretch limit of
  Section 2.2, and the exponent 1/3 of Remark 3.14.
- **Results without a proof in the paper.** The numbers of Remarks 12.19 and 12.20 (such as 1/10,
  rho_D >= 1/10, the arity d_D + 3, theta >= 1/2 and 16C) belong to results whose proofs the paper
  does not include.
- **Analytic steps.** The monotonicity step in the proof of Lemma 4.6 (a derivative), the norm bound
  on Po_v in Lemma 12.10, and the steps ||R||_1 <= 1 + Delta e^(2z^-8) and (1 + 2Delta)^n <= e^(2n Delta)
  in Lemma 12.11 are analytic. Their numeric inputs are checked.
- **Counts that come from the structure of a proof.** The numbers of hybrids and comparisons in
  Lemmas 10.2, 10.4, 10.6, 10.7, 11.3 and 11.4 and in Theorem 11.8 (such as 2h P_0 M eps_S and
  J_SP = 2n + J_R + 2J_S) are read from the order of the hybrids, not calculated.
- **Sizes of circuits described only in words.** The bound on |F'| in the proof of Lemma 11.1 and
  the term (i + J_R + 1) q_step of Lemma 11.4 involve no arithmetic beyond three units per bit.
- **Products that restate a definition.** Examples are N_B = 2w_B l_p, n_f = A_m L_y, the length of
  z_{1,0} in Lemma 9.1, and k = 6d addresses.
- **Other places in Sections 3 and 12.** The constant e_*(Q) of Section 3.1 is a definition. The
  forms 2^(1 - c_p kappa) and 2^(2 - c_p kappa) of Remark 3.15 follow at once from 2/p and 4/p,
  which are checked. The sizes in Lemma 3.23 and the onsets in Section 12.3 are not explicit.

## Checks that rest on a reading of the text

A few counts depend on how a construction described in words is measured. The scripts check them
under the reading stated in their comments:

- Remark 3.15, three random bases: the last element on the random side is uniform and independent.
- Lemma 10.7: the full adder of the simulator is counted as at most eleven gates (the script builds
  one with ten), and the size bound with 2^6 uses the size measure of Definition 3.1, as described
  in the comment of `check_fe_counts.py`.
- Lemma 12.9: each AND of 2r literals is a tree of 2r - 1 gates of fan-in two.
- Lemma 12.16: the size measure of Definition 3.1, with each gate at most three units.
