# Lean formalisation

A Lean 4 formalisation of the main theorem (Theorem 11.8, stated informally as Theorem 1.2) of *Indistinguishability Obfuscation from Bilinear Maps and Local Pseudorandomness*, its
corollaries and the results its proof uses: 103 labelled statements, all proved, using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## The main results

| Paper label | Lean statement | Lean proof |
|---|---|---|
| `thm:main` | `Obfuscation.Statements.thm_main` ([`Statements/thm_main.lean`](Obfuscation/Statements/thm_main.lean)) | `Obfuscation.thm_main` ([`Proofs/thm_main.lean`](Obfuscation/Proofs/thm_main.lean)) |
| `cor:main-subexp` | `Obfuscation.Statements.cor_main_subexp` | `Obfuscation.cor_main_subexp` |
| `cor:main-poly` | `Obfuscation.Statements.cor_main_poly` | `Obfuscation.cor_main_poly` |
| `cor:lfn` | `Obfuscation.Statements.cor_lfn` | `Obfuscation.cor_lfn` |
| `cor:local-prg` | `Obfuscation.Statements.cor_local_prg` | `Obfuscation.cor_local_prg` |
| `cor:decision-sparse-lpn` | `Obfuscation.Statements.cor_decision_sparse_lpn` | `Obfuscation.cor_decision_sparse_lpn` |

A paper label `kind:name` is stated as `Obfuscation.Statements.kind_name` in `Obfuscation/Statements/kind_name.lean`, whose
doc comment begins with the label, and is proved as `Obfuscation.kind_name` in `Obfuscation/Proofs/kind_name.lean`.
A few Lean statements have no paper label; `CORRESPONDENCE.md` says which, and how they are used.

## How the Lean relates to the paper

`CORRESPONDENCE.md` has one row per label. Each row names the Lean declarations and files and records every
difference between the Lean statement or definition and the paper's. A Lean statement that says more than the paper is
marked **Stronger**, one that says less **Partial**. `STATUS.md`, written by the audit, lists every label with its
status.

## Layout

- `Obfuscation/Defs/`: definitions.
- `Obfuscation/Statements/`: one `def <label> : Prop` per labelled statement. Assumptions are in `Statements/Assumptions/`.
- `Obfuscation/Proofs/`: one file per label, `theorem <label> : Statements.<label>`.
- `Obfuscation/Lib/`: lemmas used by the proofs.
- `Obfuscation/Sanity/`: finite checks and examples for the definitions and statements.
- `Obfuscation.lean`: imports every module.
- `scripts/`:
  - `audit.py` with `Audit.lean`: the label and axiom audit;
  - `stubs.py`: keeps `Obfuscation.lean` and the proof stubs in step with the statements.
- `proved.txt`: the labels the audit must find proved.

## Building and checking

The toolchain is pinned in `lean-toolchain` (Lean `v4.37.0-rc2`). The library depends only on
[cslib-frontier](https://github.com/cslib-community/cslib-frontier), pinned in `lakefile.toml`. Mathlib and cslib come
through its own pins.

```sh
cd lean
lake exe cache get      # the Mathlib cache
lake build              # builds every module
python3 scripts/audit.py   # every label proved, standard axioms only; writes STATUS.md
```

The kernel replay re-checks every module with `leanchecker`, one module per process. Run it from the repository root,
in a clean checkout, after the build:

```sh
ci/replay.sh 6          # 6 modules at a time
```

The script replays again, one at a time, every module that failed for lack of memory. GitHub Actions runs the same
checks on every push (`.github/workflows/ci.yml`): no `sorry` in the sources, a build in which any warning fails, the
audit, and the kernel replay. The replay of record for this release is in `lean/replay/`.

## Credits

**Libraries.** The library is written on [cslib-frontier](https://github.com/cslib-community/cslib-frontier)
(commit `cb77c89a`) and, through its pins, [cslib](https://github.com/leanprover/cslib) (`25276c4f`) and
[Mathlib](https://github.com/leanprover-community/mathlib4) (`0c200c9b`), all under the Apache License 2.0.
Lake fetches them at the revisions in `lake-manifest.json`; none of their code is included here.
`Lib/Univ/BenesInternals.lean` uses `import all` to state equations of cslib-frontier's Beneš routing function,
which that library does not expose. The sanity file `Sanity/UnivConstruction.lean` uses `import all` on two
cslib-frontier modules (the Beneš routing and circuit evaluation) to test their internals; no definition, statement
or proof depends on it.

**Adapted code.** `Obfuscation/Defs/MDDH.lean` is adapted from TCSlib, under the Apache License 2.0; `NOTICE` at
the repository root gives the source, the revision and the changes.

**Published results and definitions.** The table lists the published work that the Lean restates or follows.
A statement or definition file starts with a line `Provenance: <class> — <source>`, where the class is
`verifies-published` (a published theorem in concrete form, checked by the Lean proof), `published-definition`,
`standard` (folklore or textbook) or `new-here` (new in the paper, possibly adapting a cited construction).
Files written before this convention have no such line; `CORRESPONDENCE.md` gives the sources of every label.
The `Outside Lean:` line of a proof or `Lib` file, where present, names the outside declarations it uses.

| Source | What the Lean restates or follows |
|---|---|
| [BV15] | Single-key FE (Def. 2.1, `def_fe_1key`) and iO (Def. 2.2, `def_io`), iO being the notion of [BGIRSVY01]; the compiler from FE to iO (Thms. 3.2–3.3), proved in a uniform-cap variant as `thm_compiler` and used by `thm_main` |
| [Wee20], after [EHKRV13] | The quadratic FE scheme of App. A (`def_quad_scheme`, `lem_quad_correct`) and the argument of §3.3 (`lem_quad_instance`); MDDH and bilateral 2-Lin (`asm_mddh`, `asm_bilateral`, `asm_bilateral_row`) |
| [GJLS21] | Bilateral DLIN (Def. 3.3), related to `asm_bilateral_row` |
| [RVV24] | LFN (Def. 8), local PRGs (Def. 5) and decision sparse LPN (Def. 7): `asm_lfn`, `asm_local_prg`, `asm_dslpn`, `LocalDesc`, `SparseMat`; its remarks on p. 21, proved as `lem_prg_lfn` and `lem_dslpn_lfn`; structured-seed PRGs (Defs. 9–13), compared with `def_sprg` |
| [ABCM25] | Structured-seed local PRGs (Def. 4.7), compared with `def_sprg` |
| [GGM86]; [BW13], [BGI14], [KPTZ13] | The tree PRF and its puncturing: `def_tree`, `lem_prf_from_prg`, `lem_sym_from_prg` |
| [IK00] | Formula encodings: `def_formula_graph`, `def_formula_system`, `lem_formula_encoding`, `lem_triangular_mask` |
| [Ben64], [Wak68], [Val76], [Lei92]; [Kőn16], [Gab76] | The universal circuit (`thm_univ`, on cslib-frontier's Beneš network) and the routing network (`def_routing_network`, `lem_routing`) |
| [AMS12, §2.2], [STD17, §2] | The matching partition and matching identity: `def_partition`, `lem_matching_partition`, `def_row_groups`, `lem_matching_identity`, `lem_layer` |
| [Yao86], [BMR90], [GHV10], [HvdHJ25] | Garbling with label-linear pads in the exponent: `def_exp_garbling`, `lem_exp_garbling_hybrid` |
| [BS] | The general bound behind `lem_modp_draw` |

[JLS22] and [LM18] are cited in `lem_xor_generator` for related uses of XOR.

### References

- [ABCM25] B. Applebaum, D. Bui, G. Couteau, N. Melissaris. Structured-seed local pseudorandom generators and their applications. APPROX/RANDOM 2025.
- [AMS12] N. Alon, A. Moitra, B. Sudakov. Nearly complete graphs decomposable into large induced matchings and their applications. STOC 2012.
- [Ben64] V. E. Beneš. Optimal rearrangeable multistage connecting networks. Bell System Technical Journal, 1964.
- [BGI14] E. Boyle, S. Goldwasser, I. Ivan. Functional signatures and pseudorandom functions. PKC 2014.
- [BGIRSVY01] B. Barak, O. Goldreich, R. Impagliazzo, S. Rudich, A. Sahai, S. Vadhan, K. Yang. On the (im)possibility of obfuscating programs. CRYPTO 2001.
- [BMR90] D. Beaver, S. Micali, P. Rogaway. The round complexity of secure protocols. STOC 1990.
- [BS] D. Boneh, V. Shoup. A Graduate Course in Applied Cryptography.
- [BV15] N. Bitansky, V. Vaikuntanathan. Indistinguishability obfuscation from functional encryption. FOCS 2015.
- [BW13] D. Boneh, B. Waters. Constrained pseudorandom functions and their applications. ASIACRYPT 2013.
- [EHKRV13] A. Escala, G. Herold, E. Kiltz, C. Ràfols, J. Villar. An algebraic framework for Diffie–Hellman assumptions. CRYPTO 2013.
- [Gab76] H. N. Gabow. Using Euler partitions to edge color bipartite multigraphs. Int. J. Computer and Information Sciences, 1976.
- [GGHRSW13] S. Garg, C. Gentry, S. Halevi, M. Raykova, A. Sahai, B. Waters. Candidate indistinguishability obfuscation and functional encryption for all circuits. FOCS 2013.
- [GGM86] O. Goldreich, S. Goldwasser, S. Micali. How to construct random functions. J. ACM, 1986.
- [GHV10] C. Gentry, S. Halevi, V. Vaikuntanathan. i-Hop homomorphic encryption and rerandomizable Yao circuits. CRYPTO 2010.
- [GJLS21] R. Gay, A. Jain, H. Lin, A. Sahai. Indistinguishability obfuscation from simple-to-state hard problems: new assumptions, new techniques, and simplification. EUROCRYPT 2021.
- [HvdHJ25] R. Heitjohann, J. von der Heyden, T. Jager. Rerandomizable garbling, revisited. CRYPTO 2025.
- [IK00] Y. Ishai, E. Kushilevitz. Randomizing polynomials: a new representation with applications to round-efficient secure computation. FOCS 2000.
- [JLS22] A. Jain, H. Lin, A. Sahai. Indistinguishability obfuscation from LPN over F_p, DLIN, and PRGs in NC⁰. EUROCRYPT 2022.
- [KPTZ13] A. Kiayias, S. Papadopoulos, N. Triandopoulos, T. Zacharias. Delegatable pseudorandom functions and applications. CCS 2013.
- [Kőn16] D. Kőnig. Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre. Mathematische Annalen, 1916.
- [Lei92] F. T. Leighton. Introduction to Parallel Algorithms and Architectures: Arrays, Trees, Hypercubes. Morgan Kaufmann, 1992.
- [LM18] H. Lin, C. Matt. Pseudo flawed-smudging generators and their application to indistinguishability obfuscation. Cryptology ePrint Archive 2018/646.
- [RVV24] S. Ragavan, N. Vafa, V. Vaikuntanathan. Indistinguishability obfuscation from bilinear maps and LPN variants. TCC 2024.
- [STD17] K. Shanmugam, A. M. Tulino, A. G. Dimakis. Coded caching with linear subpacketization is possible using Ruzsa–Szemerédi graphs. ISIT 2017.
- [Val76] L. G. Valiant. Universal circuits (preliminary report). STOC 1976.
- [Wak68] A. Waksman. A permutation network. J. ACM, 1968.
- [Wee20] H. Wee. Functional encryption for quadratic functions from k-Lin, revisited. TCC 2020.
- [Yao86] A. C. Yao. How to generate and exchange secrets. FOCS 1986.
