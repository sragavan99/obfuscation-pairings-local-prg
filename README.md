# Indistinguishability Obfuscation from Bilinear Maps and Local Pseudorandomness

Aparna Gupte (MIT), Seyoon Ragavan (MIT), Vinod Vaikuntanathan (MIT & RESI)

This repository holds the Lean 4 formalisation that accompanies the paper. The paper will be added here.

| Folder | Contents |
|---|---|
| `lean/` | The formalisation of the paper's Theorem 1, its corollaries and the results its proof uses: 103 labelled statements, all proved, using only the standard axioms. See `lean/README.md` for how to build and check it and how each Lean statement relates to the paper (`lean/CORRESPONDENCE.md`). |
| `ci/` | The kernel replay script (`ci/replay.sh`). GitHub Actions runs the checks on every push (`.github/workflows/ci.yml`): no `sorry` in the sources, a build in which any warning fails, the audit of labels and axioms, and, once the repository is public, the kernel replay. |
