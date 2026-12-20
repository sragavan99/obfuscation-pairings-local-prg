# Indistinguishability Obfuscation from Bilinear Maps and Local Pseudorandomness

Aparna Gupte (MIT), Seyoon Ragavan (MIT), Vinod Vaikuntanathan (MIT & RESI)

This repository accompanies the paper, which is included as [`paper/obfuscation-pairings-local-prg.pdf`](paper/obfuscation-pairings-local-prg.pdf). It holds:

| Folder | Contents |
|---|---|
| `lean/` | The formalisation of the paper's main theorem (Theorem 11.8, stated informally as Theorem 1.2), its corollaries and the results its proof uses: 103 labelled statements, all proved, using only the standard axioms. The library has been replayed by Lean's kernel checker (`lean/replay/`). See `lean/README.md` for how to build and check it and how each Lean statement relates to the paper (`lean/CORRESPONDENCE.md`). |
| `scripts/` | The eleven Python scripts that recompute the numbers the paper obtains by calculation (413 checks), with `check_all.py`, which runs them all, and each script's output. See `scripts/README.md`. |
| `ci/` | The kernel replay script (`ci/replay.sh`). GitHub Actions is set up to run the checks on every push once Actions are enabled for this repository (`.github/workflows/ci.yml`); until then the kernel replay of record is the one in `lean/replay/`. The checks are: no `sorry` in the sources, a build in which any warning fails, the audit of labels and axioms, and, once the repository is public, the kernel replay. |
| `paper/` | The paper as PDF, its LaTeX source (`paper/source/`), and `paper/labels.json`, which maps the paper's labels to the numbers and pages the PDF prints and to their Lean names. |

## The paper and this repository

`paper/labels.json` lists every labelled result, definition and section of the PDF, with the number, title and page the PDF prints. For each result and definition it also gives the Lean name and the badge the PDF shows, if any. It records the PDF's SHA-256 and the commit of this repository that the badges link to (`lean_commit`).

- **From the paper to Lean.** Each formalised result and definition in the PDF has a green badge after its heading, which links to the Lean statement and its proof.
  - `variant` marks a statement that the Lean states differently, in a way a reader should know.
  - `partial` marks a result of which the Lean states a part or a weaker form.
  - `formal version` marks an informal statement of the introduction whose formal versions are formalised.

  The statement itself notes each difference, and `lean/CORRESPONDENCE.md` gives the details. The links go to a fixed commit of this repository, so they keep working as the repository changes.
- **From Lean to the paper.** For the proved results in the table below, the Lean name is the paper label with `:` and `-` replaced by `_`; the badges of definitions and assumptions give their Lean names directly. For example, `lem:matching-identity` (Lemma 6.6) is stated as `Obfuscation.Statements.lem_matching_identity` in `lean/Obfuscation/Statements/lem_matching_identity.lean` and proved as `Obfuscation.lem_matching_identity` in `lean/Obfuscation/Proofs/lem_matching_identity.lean`. The table below gives each proved result by its number and page in the PDF.

## What is proved

78 results of the paper are stated and proved in Lean. "(partial)" marks the two results with a partial badge, and "(variant)" the result with a variant badge.

| Paper | Title | Page | Lean name |
|---|---|---|---|
| Lemma 3.4 | Post-processing | 20 | `lem_post` |
| Lemma 3.5 | Fixing coins | 21 | `lem_coinfix` |
| Lemma 3.6 | Hybrids | 21 | `lem_hybrid` |
| Theorem 3.11 | Fixed-length version of [BV15], per test size (variant) | 23 | `thm_compiler` |
| Lemma 3.16 | Other widths and one source group | 26 | `lem_bilateral_width` |
| Lemma 3.18 | Group parameters | 28 | `lem_group_params` |
| Lemma 3.19 | Drawing field elements | 28 | `lem_modp_draw` |
| Lemma 3.21 | Correctness of the quadratic scheme | 29 | `lem_quad_correct` |
| Lemma 3.22 | Decoding at level zero | 29 | `lem_root_decode` |
| Lemma 3.23 | Quadratic FE: one level; adapted from [Wee20, Sec. 3.3] | 30 | `lem_quad_instance` |
| Remark 4.2 | Mixtures and weights | 33 | `rem_sprg_strength` |
| Lemma 4.6 | Capacity | 35 | `lem_capacity` |
| Lemma 4.8 | Evaluation from the compiled wiring | 35 | `lem_tape_wiring` |
| Lemma 5.1 | First good index | 36 | `lem_first_good` |
| Theorem 5.3 | Routing layout | 38 | `lem_routing` |
| Lemma 5.7 | Dimensions | 42 | `lem_dims` |
| Lemma 5.9 | Local access | 42 | `lem_local_randomness` |
| Lemma 5.11 | Evaluation in the exponent (partial) | 44 | `lem_exp_garbling_correct` |
| Lemma 5.13 | Range of a row | 44 | `lem_open_power_range` |
| Lemma 5.15 | Formulas | 45 | `lem_formula` |
| Lemma 5.16 | Encoding of formulas | 46 | `lem_formula_encoding` |
| Lemma 5.17 | Masking the system | 46 | `lem_triangular_mask` |
| Lemma 5.20 | Recombination | 47 | `lem_share_correct` |
| Lemma 5.21 | Counts | 48 | `lem_template_counts` |
| Lemma 6.2 | Floors | 49 | `lem_bd_floors` |
| Lemma 6.4 | Rebucketing | 50 | `lem_rebucket` |
| Lemma 6.6 | Matching identity; adapted from [STD17, Sec. 2] | 51 | `lem_matching_identity` |
| Lemma 6.8 | Matchings; adapted from [AMS12, Sec. 2.2] | 52 | `lem_matching_partition` |
| Lemma 6.9 | Lists | 53 | `lem_cross_lists` |
| Lemma 6.10 | Subtraction child | 54 | `lem_cross_descent` |
| Lemma 6.11 | Weighted children | 55 | `lem_weighted_descent` |
| Theorem 6.12 | Bilinear decomposition, one round; its matching identity adapted from [STD17, Sec. 2] | 56 | `lem_layer` |
| Corollary 6.14 | Realisation | 58 | `cor_layer_realise` |
| Lemma 6.16 | Structure of descent forests | 58 | `lem_descent_terminates` |
| Lemma 6.17 | Growth of a descent forest | 59 | `lem_forest_count` |
| Lemma 6.18 | Costs of a node | 59 | `lem_costs` |
| Lemma 6.19 | The warm-up's schedule | 60 | `lem_tile_schedule` |
| Corollary 6.20 | Decoding and length on the warm-up's schedule | 60 | `cor_tile` |
| Lemma 6.22 | Properties of the construction's schedule | 61 | `lem_schedule` |
| Lemma 6.23 | The direct-branch test | 62 | `lem_direct_test` |
| Lemma 6.24 | Digit parameters | 63 | `lem_digit_facts` |
| Lemma 6.25 | Cells of the construction's forest | 63 | `lem_count` |
| Lemma 6.26 | History rows | 63 | `lem_history_rows` |
| Lemma 6.27 | Costs at the construction's nodes | 64 | `lem_node_costs` |
| Lemma 6.28 | List total | 64 | `lem_list_length` |
| Corollary 6.29 | Descents on the construction's schedule | 65 | `cor_descents` |
| Lemma 8.2 | The omitted entries | 70 | `lem_missing_entries` |
| Lemma 8.4 | Realisation of keyed column selection | 72 | `lem_selector_realization` |
| Lemma 8.5 | Correctness of keyed column selection | 73 | `lem_selector_correct` |
| Lemma 8.6 | Masked shares | 74 | `lem_masked_shares` |
| Lemma 9.1 | Pattern forms | 75 | `lem_pattern_forms` |
| Theorem 9.4 | Correctness | 78 | `thm_fe_correct` |
| Lemma 9.5 | Lengths | 79 | `lem_lengths` |
| Lemma 9.6 | Short side | 79 | `lem_short_side` |
| Lemma 9.7 | Public work | 80 | `lem_public_work` |
| Theorem 9.9 | Sublinear encryption | 81 | `thm_fe_sublinear` |
| Theorem 9.10 | Single-key FE | 81 | `thm_fe_1key` |
| Lemma 10.2 | Keyed column selection | 83 | `lem_selector` |
| Lemma 10.3 | Order of the hybrids | 84 | `lem_order` |
| Lemma 10.4 | Share switch | 85 | `lem_share_switch` |
| Lemma 10.5 | Simulation from one uniform share | 86 | `lem_one_share_sim` |
| Lemma 10.6 | Hiding the inactive labels | 86 | `lem_exp_garbling_hybrid` |
| Lemma 10.7 | Selective security, concrete form | 87 | `lem_fe_selective` |
| Lemma 11.1 | XOR generator | 90 | `lem_xor_generator` |
| Remark 11.2 | A fully secure PRG from the hypothesis (partial) | 91 | `rem_prg_from_hypothesis` |
| Lemma 11.3 | One-time encryption from the hypothesis | 91 | `lem_sym_from_prg` |
| Lemma 11.4 | Puncturable PRF from the hypothesis | 92 | `lem_prf_from_prg` |
| Lemma 11.7 | Native lengths | 96 | `lem_native_lengths` |
| Theorem 11.8 | Main theorem, concrete form | 97 | `thm_main` |
| Corollary 11.10 | Sub-exponential security | 99 | `cor_main_subexp` |
| Corollary 11.11 | Security against polynomial-size tests | 100 | `cor_main_poly` |
| Lemma 12.2 | Canonical description | 102 | `lem_canonical_description` |
| Lemma 12.4 | Pointwise domination | 103 | `lem_lfn_dominate` |
| Lemma 12.12 | A structured-seed local PRG from LFN | 107 | `lem_lfn_to_sprg` |
| Corollary 12.14 | iO from LFN | 109 | `cor_lfn` |
| Corollary 12.15 | iO from a local PRG | 110 | `cor_local_prg` |
| Lemma 12.16 | Decision sparse LPN as LFN | 111 | `lem_dslpn_lfn` |
| Corollary 12.17 | iO from decision sparse LPN | 111 | `cor_decision_sparse_lpn` |

Each proof uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the formalisation contains no `sorry`; `lean/README.md` says how to check both. The PDF also tags 34 definitions and assumptions (3 of them as variants), which `paper/labels.json` lists. What is not formalised is listed in `lean/README.md` and `lean/CORRESPONDENCE.md`.

## Versions

- **Version 1** (20 December 2026). First release.

## Credits, licence and use of AI

The Lean library is built on cslib-frontier, cslib and Mathlib (Apache License 2.0), which are fetched by Lake and
not included here. One file is adapted from TCSlib (Apache License 2.0; see `NOTICE`). `lean/README.md` lists the
published results and definitions the Lean restates. The code in `lean/`, `scripts/`, `ci/` and `.github/` is
under the MIT License (`LICENSE`), with the exception stated there. The files in `paper/` (the paper's PDF, its LaTeX
source and `labels.json`) are under the Creative Commons Attribution 4.0 International License (`paper/LICENSE`).

As the paper's Statement on AI Use describes, the results were found, proved and written up with extensive use of
AI models. GPT-6.2 Sol formalised the paper in Lean, in runs coordinated by Claude Opus 5.5, and GPT-6 Astra and
Claude models audited the Lean statements against the paper. The authors are responsible for the paper and this
repository, including any errors.
