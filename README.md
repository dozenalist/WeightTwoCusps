# WeightTwoCusps

Construct bases of cusp forms and prove their Fourier coefficients in Lean 4.
The project uses Mathlib, TauCeti and Lean 4.35.0.

## A basis in weight 40

```lean
import Eisenstein.CuspBasis

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane
open scoped MatrixGroups

@[cusp_basis_simps] noncomputable def B : Module.Basis (Fin 3) ℂ (CuspForm 𝒮ℒ 40) := by
  cusp_basis

#print_cusp_basis B 4

example : (qExpansion 1 (B 2 : ℍ → ℂ)).coeff 3 = 1 := by
  eisenstein_coeff using B_2_first_coeffs
```

Each row starts at degree zero. The example prints `[0, 1, 0, 0]`,
`[0, 0, 1, 0]` and `[0, 0, 0, 1]`. See the
[cusp basis guide](Eisenstein/CuspBasis/README.md) for nontrivial characters,
reconstruction from coefficients and options for integral and triangular bases.

## What Lean proves

For every positive level $N$, weight $k \ge 3$ and Dirichlet character $\chi$,
the search constructs a basis of $S_k(\Gamma_0(N),\chi)$ from Eisenstein
products. This includes the empty basis. The [total correctness theorems](Eisenstein/CuspBasis/Search/Complete.lean)
live in `WeightTwoCusps.Eisenstein.CuspBasis.Search`.

* `basis_eq_ok` proves success for each valid Conrey label in either ordering,
  with or without Hecke translates. `basis_ok` proves that the returned forms,
  in that order, constitute a basis.
* `basisWithExpansion_eq_ok` proves success and correctness through any requested
  degree. `exists_correctSelection` gives a suitable label for every character.
* The [Borisov–Gunnells theorem](Eisenstein/CuspBasis/Search/BorisovGunnells.lean)
  supplies the spanning result. The [proof guide](Eisenstein/CuspBasis/README.md#why-the-search-succeeds)
  describes the period calculation, nonvanishing and reduction to ordinary products.

Plain `cusp_basis` and `@[cusp_basis_simps]` apply these theorems without
replaying the search in the kernel. Printing evaluates the executable.
Proving a specific numeral still requires a checked calculation.
[Benchmarks](Eisenstein/CuspBasis/BENCHMARKS.md) measure these steps separately.

Weight two has a conditional search theorem, `basis_ok_of_run`. For the
trivial character, the project also provides
[99 explicit nonzero eta-quotient bases](WeightTwoCusps/Levels/HasEtaQuotientBasis/README.md)
and [level data through 500](WeightTwoCusps/Levels/HasEtaQuotientBasis/TABLE.md).
The supporting forms at levels without a complete eta basis enter via
[oldforms](WeightTwoCusps/Oldforms/README.md).

## Build and run

Install [elan](https://github.com/leanprover/elan). Use the pinned dependencies
in `lake-manifest.json`. To build just the product basis tactic, run

```sh
lake exe cache get
lake build Eisenstein.CuspBasis
```

To [generate a basis as JSON](Eisenstein/README.md#generate-a-basis-as-json), run

```sh
lake env lean --run Eisenstein/scripts/product_basis.lean 1 12 1 4 --ordinary-only
```

The arguments specify level, weight, Conrey label and final degree. This returns
the basis consisting of $\Delta$ and its coefficients $0,1,-24,252,-1472$.

For the full library, make `python3` available to replay the
[determinant witnesses](det_ne_zero_witnesses/) and run `lake build`.
`import WeightTwoCusps` exports the full library with the complete eta bases.
`import WeightTwoCusps.Tactic` gives the eta tactics alone. The old generated
product catalogue has been retired. Use `import Eisenstein.CuspBasis` to
generate bases on demand or `lake build Eisenstein.Weights` to check the
[independent examples](Eisenstein/Weights/README.md).

## Further reading

* [Character dimension formulas](Dimension/Character/README.md) establish the
  finrank at every positive level and weight at least two.
* [Eisenstein series](Eisenstein/README.md) explains Fourier normalization and
  the coefficient tactics.
* [Eta quotients](WeightTwoCusps/EtaQuotient/README.md) and
  [basis certificates](WeightTwoCusps/Basis/README.md) cover modularity,
  coefficient tables, linear independence and spanning.
* [Contributing](CONTRIBUTING.md) describes proof standards and validation.
  The dimension development incorporates attributed material from Anthropic's
  `fermats-last-theorem`. See the [source and license notices](Dimension/FLT/README.md).
