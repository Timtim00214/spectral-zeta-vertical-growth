# Polynomial growth of spectral zeta functions on vertical lines

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24863738.svg)](https://doi.org/10.5281/zenodo.24863738)

This repository contains the English paper, its LaTeX source, the plain-text proof, the review notes, and the Lean 4 formalization for the following result.

Let (M^n,g) be a closed Riemannian manifold and let ζ(Δ_g;s) be the spectral zeta function of its Laplacian. For every δ in (0,1), with κ = 2δ, there is a constant C, depending only on (M,g) and δ, such that

    |ζ(Δ_g; n/2 − δ + iy)| ≤ C (1 + |y|)^(2δ)    (y ∈ ℝ).

In particular, on the vertical line Re s = n/2 − δ the zeta function has at most polynomial growth of order 2δ. The proof uses the Lapointe–Polterovich–Safarov kernel estimate for the oscillatory part and the Li–Strohmaier local counting function for the smooth part; the key point is that the coefficient at u^(n−2) is the residue at z = n − 1, which vanishes for the pole set in the problem.

The note answers Problem 9 of the CUHK-Shenzhen AI Math Problems list. The problem statement is included as `problem.md` for provenance.

The published version is available on Zenodo:

- DOI: [10.5281/zenodo.24863738](https://doi.org/10.5281/zenodo.24863738)
- Record: <https://zenodo.org/records/24863738>

## Contents

| Path | Contents |
|---|---|
| `solution.pdf` | Typeset English paper (2 pages) |
| `solution.tex` | LaTeX source of the paper |
| `solution.txt` | Plain-text proof (46 lines of LaTeX-style mathematics) |
| `problem.md` | Original problem statement, included for provenance |
| `notes.txt` | Short notes prepared for the submission form |
| `audit.md` | Independent review record: what was checked, and where Lean stops |
| `lean/` | Lean 4 formalization of the conditional analytic assembly (11 modules, build logs, `verify.sh`, and `lean/README.md`) |
| `CITATION.cff` | Citation metadata |

The Chinese translation, the popular Chinese exposition, and their LaTeX sources are **not** part of this repository.

## Formal verification: scope and boundary

The Lean 4 modules compile and contain no `sorry`. They verify the analytic assembly **after** the following inputs are granted:

- the Weyl counting bound;
- meromorphic continuation of the zeta function;
- the LPS kernel estimate;
- the Li–Strohmaier local counting expansion;
- the identification of the smoothed density with the spectral Mellin integral.

These inputs are explicit hypotheses in the final theorem, not theorems proved in Lean. The Lean development is therefore **not** an end-to-end formalization of the original statement. The written proof in `solution.txt` carries the mathematical argument; the Lean code is a check of the conditional algebraic/analytic assembly.

`lean/README.md` and `audit.md` state this boundary in more detail. The build record is 11/11 modules with return code 0; the 41 `#print axioms` entries contain only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

## Reproducing the Lean check

See [`lean/README.md`](lean/README.md). The check was run with Lean 4 and Mathlib; the repository includes `lean/verify.sh` and the per-module build logs.

## License

The text and source files in this repository are released under the Creative Commons Attribution 4.0 International license (CC BY 4.0), matching the Zenodo record.

## Citation

If you use this work, please cite the Zenodo record:

    @misc{tan2026spectralzeta,
      author       = {Tan, Rui},
      title        = {Polynomial growth of spectral zeta functions on vertical lines},
      year         = {2026},
      publisher    = {Zenodo},
      doi          = {10.5281/zenodo.24863738},
      url          = {https://doi.org/10.5281/zenodo.24863738}
    }
