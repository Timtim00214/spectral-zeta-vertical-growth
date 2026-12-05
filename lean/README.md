# Lean 4 sources (11 modules)

> Boundary note: the words "solution" and "final formalized solution" in the source docstrings are shorthand. Their precise meaning is "a conditional theorem under the spectral inputs listed in the Boundary section". The root `README.md` (Boundary) and `audit.md` (Section 2) give the accurate statement.

## Contents

| File | Role |
|---|---|
| `*.lean` | 11 modules, self-contained on top of Mathlib |
| `build-log.txt` | Full build output (11/11; the 41 axiom reports are in `logs/`) |
| `logs/` | Per-module build logs, including the actual `#print axioms` output |
| `verify.sh` | Local guard script (set the toolchain path for your environment) |

Module dependencies:

```
Mathlib ─┬─ ShellSum            (Weyl bound ⇒ logarithmic shell summation)
         ├─ SpectralZetaCore    (kernel estimate ⇒ vertical bound for Z₁; hZ₀_rep ⇒ (A.6))
         ├─ RouteA              (pole term, compact interval, tail, exponential assembly)
         ├─ SpectralTail, RouteBParams, GammaLower, MellinContinuation
         ├─ ZetaGrowth
         └─ SpectralZetaComplete (continuation + main theorem; imports RouteA/SpectralZetaCore/ShellSum)
HeatGrowth ← ZetaGrowth, GammaLower, MellinContinuation
LiteratureGrowth (independent)
```

## Toolchain

- Lean `4.36.0` (`leanprover/lean4:v4.36.0`)
- Mathlib git HEAD `57a7fed010852707da48a31fcae4edae58d8f4ba`
- Per-module limits during the build: 8192 MiB, 90 seconds, single-threaded

The modules import each other by bare names (for example `import RouteA`), so all 11 files must be compiled in the same directory, and that directory must be able to find Mathlib's oleans.

## Reproducing the check

The local run uses a guard script with an olean search path and calls `lean` module by module:

```bash
LEAN_CHECK=/path/to/lean_check.sh bash verify.sh
```

`verify.sh` copies the sources to a temporary directory on the same drive, compiles the 11 modules, verifies that the source SHA-256 hashes did not change, and finally prints `ALL ELEVEN MODULES OK`. If you already have a Lake project, you can also put the 11 files in `src/` (`srcDir = "src"`) and run `lake build`, provided the Mathlib version matches the one above.

## Expected result

- 11 modules with `rc=0`; the final log line is `ALL ELEVEN MODULES OK`;
- 41 `#print axioms` entries (see `logs/`), all equal to `[propext, Classical.choice, Quot.sound]`;
- no `sorry`, `admit`, `axiom`, or `native_decide`;
- only linter-level `warning`s (unused variables, `<;>` style), no `error`s.

`GammaLower` and `MellinContinuation` have no `#print axioms` of their own; their conclusions are covered by theorems in `HeatGrowth`. `SpectralZetaComplete` does not import these two files, and the final Route A module does not use them. Note that `HeatGrowth` is not on the final dependency chain of Route A; it is an independent route.

## Boundary

These theorems take abstract spectral data as parameters (Weyl bound, kernel estimate, smoothed density, integral representation, and so on). The machine check covers "the analytic reasoning after these inputs are granted"; it does not construct the spectral data on a real manifold.
