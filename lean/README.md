# Lean formalisation

A Lean 4 formalisation of Theorem 1 of *Indistinguishability Obfuscation from Bilinear Maps and Local Pseudorandomness*, its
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

The script replays again, one at a time, every module that failed for lack of memory. GitHub Actions runs the same checks on every push
(`.github/workflows/ci.yml`): no `sorry` in the sources, a build in which any warning fails, the audit, and, once the
repository is public, the kernel replay.

## Credits

The library builds on cslib-frontier, cslib and Mathlib. The `Provenance:` line at the top of each statement and
definition file names the published result or definition it restates, if any. The `Outside Lean:` line of each proof
file names the outside declarations the proof uses.
