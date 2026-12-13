# Contributing cusp-form bases

The library constructs bases of cusp forms, computes their Fourier coefficients
and proves those results. Include a use in a basis construction or its tests
when adding general infrastructure.

## Lean conventions

* Search the pinned Mathlib and TauCeti sources before introducing a declaration.
  Use their existing statements, notation, bundled maps and instances wherever
  possible. Check types with `#check` and look for matching hypotheses with
  `exact?` or `apply?`.
* Follow [Mathlib style](https://leanprover-community.github.io/contribute/style.html)
  and the [naming conventions](https://leanprover-community.github.io/contribute/naming.html).
  Use `module`, explicit imports, a module docstring and docstrings for public
  definitions. Keep imports public only where needed by the exported interface.
  Preserve attribution and license notices when moving code.
* Use `have` and `let` for one-use steps. Keep implementation lemmas private.
  Introduce a named definition when it expresses a mathematical object, a
  reusable algorithm or an invariant shared by several proofs.
* Prefer short, focused files and lines of at most 100 characters. Keep option
  changes local. Explain any extra heartbeat budget at the proof that needs it.
  Resolve new Mathlib linter warnings at their source.
* Proofs may depend only on `propext`, `Classical.choice` and `Quot.sound`,
  following [TauCeti](https://github.com/TauCetiProject/TauCeti). Avoid
  `sorry`, `admit`, `native_decide` and custom axioms. Executable checks
  such as `#guard` supplement proofs.

## Search and tactics

Keep the executable, its correctness theorems and the user tactics separate.
For weight at least three, apply `Search.correctSelection` or the corresponding
total correctness theorem. A declaration should be able to keep the selected
expressions and rows symbolic. Test the basis order, empty spaces, nonprincipal
characters and the last requested Fourier coefficient. Check additional
properties such as integrality explicitly.

Put examples in test modules. Generate product bases on demand. The
[eta level guide](WeightTwoCusps/Levels/HasEtaQuotientBasis/README.md)
describes how to contribute an explicit eta basis and its supporting forms.

## Validation

Use the checked-in toolchain and manifest. Run the relevant targets while
developing, then run the full build and the same checks as [CI](.github/workflows/lean_action_ci.yml).

```sh
lake build
lake build Eisenstein.Weights Eisenstein.CuspBasis.Tests Eisenstein.CuspBasis.SimpsTests \
  Eisenstein.CuspBasis.NonprincipalTests Eisenstein.CuspBasis.Search.Tests \
  Eisenstein.CuspBasis.CharacterIdentificationTests Eisenstein.CuspBasis.ReconstructAutoTests \
  Eisenstein.CuspBasis.HexInverseTests Eisenstein.CuspBasis.WeightThreeTests \
  Eisenstein.CuspBasis.CuspConstantsTests Eisenstein.CuspBasis.InfinityCancellationTests \
  Eisenstein.CuspBasis.PrimitiveFactorTests Eisenstein.CuspBasis.ReconstructionTests \
  Eisenstein.CuspProduct.Tests Eisenstein.Tactic.Tests WeightTwoCusps.Basis.Tests
lake env lean scripts/CheckBasisAxioms.lean
git diff --check
```

The [axiom check](scripts/CheckBasisAxioms.lean) examines the public dependencies
of the basis libraries. The [tactic tests](Eisenstein/CuspBasis/Tests.lean)
also check generated declarations. For performance changes, run the
[benchmark](Eisenstein/CuspBasis/BENCHMARKS.md) and report search, expansion,
declaration and coefficient proof timings separately.
