# Arakawa–Moreau Formal Audit

This repository contains a Lean 4 formal audit accompanying the paper on the Arakawa–Moreau maximal-ideal conjecture.

## Scope

The main source file is:

`ArakawaMoreauFormalAudit.lean`

The Lean development is a **kernel-checked formal audit modulo explicitly stated VOA/BRST/DS literature interfaces**. It checks the paper-local logical architecture, finite Casimir/root computations, extremal-line arguments, reduced-simplicity deductions, and affine-lifting/maximality deductions encoded in the source.

It is **not** a from-definitions formalization of vertex operator algebras, BRST reduction, or minimal W-algebras. Foundational/literature inputs that are not reproved are exposed as explicit theorem parameters in the Lean source.

## Verified build environment

- Lean: `4.34.0-rc1`
- Toolchain: `leanprover/lean4:v4.34.0-rc1`
- Mathlib: `v4.34.0-rc1`
- Mathlib commit pinned by `lake-manifest.json`: `de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11`

The project has been successfully checked with:

```text
lake build
```

A successful build of the submitted source reported:

```text
Build completed successfully (8708 jobs).
```

The exact number of jobs may vary with the local Lake/Mathlib cache and environment; successful completion without errors is the relevant criterion.

## Reproducing the build

Install Lean via `elan`, then open a terminal in the project root and run:

```text
lean --version
lake --version
lake update
lake exe cache get
lake build
```

If the Mathlib cache is already installed, `lake exe cache get` may complete quickly or have little work to do.

On VS Code, open the **entire project folder**, rather than opening only the `.lean` file.

## Project files

```text
ArakawaMoreauFormalAudit.lean   main formal-audit source
lakefile.toml                   Lake project configuration
lake-manifest.json              pinned dependency revisions
lean-toolchain                  pinned Lean toolchain
README.md                       this file
SHA256SUMS.txt                  file-integrity checksums
```

## Axiom audit

The source contains live `#print axioms` checks for selected paper-level and exact-image wrappers. Standard Lean/Mathlib foundations such as `propext`, `Classical.choice`, and `Quot.sound` may appear in this output.

Literature interfaces supplied as theorem parameters do not appear as custom axioms in `#print axioms`; therefore the appropriate description of this repository is a **formal audit modulo explicit interfaces**, not a complete from-definitions formalization of all VOA/BRST/DS background theory.

## Source integrity

The Lean source in this release package is copied byte-for-byte from the successfully built source supplied for release preparation. Its SHA-256 digest is recorded in `SHA256SUMS.txt`.
