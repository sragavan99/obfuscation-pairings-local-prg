# Indistinguishability Obfuscation from Bilinear Maps and Local Pseudorandomness

Aparna Gupte (MIT), Seyoon Ragavan (MIT), Vinod Vaikuntanathan (MIT & RESI)

This repository holds the Lean 4 formalisation that accompanies the paper. The paper will be added here.

| Folder | Contents |
|---|---|
| `lean/` | The formalisation of the paper's main theorem (Theorem 11.8, stated informally as Theorem 1.2), its corollaries and the results its proof uses: 103 labelled statements, all proved, using only the standard axioms. See `lean/README.md` for how to build and check it and how each Lean statement relates to the paper (`lean/CORRESPONDENCE.md`). |
| `scripts/` | The eleven Python scripts that recompute the numbers the paper obtains by calculation (413 checks), with `check_all.py`, which runs them all, and each script's output. See `scripts/README.md`. |
| `ci/` | The kernel replay script (`ci/replay.sh`). GitHub Actions is set up to run the checks on every push once Actions are enabled for this repository (`.github/workflows/ci.yml`); until then the kernel replay of record is the one in `lean/replay/`. The checks are: no `sorry` in the sources, a build in which any warning fails, the audit of labels and axioms, and, once the repository is public, the kernel replay. |

## Credits, licence and use of AI

The Lean library is built on cslib-frontier, cslib and Mathlib (Apache License 2.0), which are fetched by Lake and
not included here. One file is adapted from TCSlib (Apache License 2.0; see `NOTICE`). `lean/README.md` lists the
published results and definitions the Lean restates. The code in `lean/`, `scripts/`, `ci/` and `.github/` is under the MIT License (`LICENSE`), with the
exception stated there.

As the paper's Statement on AI Use describes, the results were found, proved and written up with extensive use of
AI models. GPT-6.2 Sol formalised the paper in Lean, in runs coordinated by Claude Opus 5.5, and GPT-6 Astra and
Claude models audited the Lean statements against the paper. The authors are responsible for the paper and this
repository, including any errors.
