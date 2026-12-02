# On-demand cusp bases

`import Eisenstein.CuspBasis` exposes the basis tactic, coefficient attributes
and Sturm reconstruction. Nonempty automatic searches need PARI/GP with its
modular forms package. Install `gp` on the path on Unix. On Windows the
adapter uses `gp.exe` or a WSL installation with `gp` on its path. Set
`CUSP_BASIS_WSL_DISTRO` if GP lives in a nondefault WSL distribution.

```lean
import Eisenstein.CuspBasis

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane
noncomputable section

abbrev S := cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1)

@[cusp_basis_simps] def B : Module.Basis (Fin 1) ℂ S := by
  cusp_basis +upper_triangular

#print_cusp_basis B 4  -- B 0 = [0, 1, -24, 252]
#print_cusp_basis B    -- use the Sturm bound as the coefficient count

example : (qExpansion 1 ((B 0).val : ℍ → ℂ)).coeff 2 = -24 := by
  eisenstein_coeff using B_0_first_coeffs

@[cusp_form_simps] def twiceDelta : S := by
  cusp_form_from_coeffs [0, 2] using B

example : first_coeffs 2 twiceDelta.val = [0, 2] := twiceDelta_first_coeffs
```

The print command reads each certified row starting at the constant term.
An explicit count of 100 prints the entire cache. To include the coefficient
at the Sturm bound itself, request one more than the bound.

The number in `Fin n` is checked against the computed dimension. Dimension
zero can often be proved immediately, including by parity. For a principal
character use `1`. Named `Conrey.LevelN.CharA.character` constants and their
reducible aliases select the corresponding label. A local equality in either
direction can identify a character variable with one of these characters.
For another presentation write `cusp_basis (conrey := a)` and supply the
character equality when needed. [Character identification examples](CharacterIdentificationTests.lean)

## Checking an exported matrix

From the repository root, generate a single matrix certificate and run Lean on it.

```sh
python3 Eisenstein/scripts/import_matrix.py --case 4 7 3 -o tmp/GPMatrix.lean
lake lean tmp/GPMatrix.lean
```

The arguments to `--case` are level, weight and Conrey label. The importer also accepts
a single JSON record on standard input. Its `productIds` maps Lean indices to the
used one-based GP columns, including gaps. `products` reconstructs each factor
and its Hecke translate. For catalogue levels the importer supplies the named
Conrey characters and checks coverage of the singular cusps.

Lean checks `B*C = 0`, `A*C = minor` and `D*minor = 1` using integer polynomial
arithmetic and one verified relation at the positive primitive root. GP obtains
candidate cusp entries from `mfslashexpansion` on its Eisenstein subspace and
recovers product coordinates there by Sturm comparison. The generated
`basisOfEntries` requires Lean proofs of cusp coverage, the analytic cusp
and Fourier entries, and the dimension bound. At catalogue levels, `basis` supplies
the coverage proof and `basis_apply` identifies its entries using `usedCharacter`.
[Matrix theorem](Matrix.lean) · [Integer checker](CyclotomicMatrix.lean) · [GP export](../scripts/export_product_bases.gp)

`python3 Eisenstein/scripts/test_matrix_export.py --lean-fixture tmp/GPMatrixRegression.lean`
emits one Lean file for a rational character, a nonreal character with common root
of order 156, and an empty basis. Run `lake lean tmp/GPMatrixRegression.lean`
to see the time Lean spends on each of the matrix identities.

`+upper_triangular` orders the basis by strictly increasing first nonzero
degree. The matrix with basis vectors as rows and Fourier degrees as columns
is in row echelon form. `+integral` scales each vector until **all** of its
coefficients are rational integers, including coefficients past the Sturm
bound. The combination of flags can produce a nonunit pivot. The result is a
complex basis consisting of integral forms. A basis for a saturated integral
lattice would require a further saturation calculation.

Use `cusp_basis_property B` to retrieve the stored proof on a goal of the form
`HasIncreasingPivots (fun i ↦ ((B i).val : ℍ → ℂ)) rows` or
`HasIntegralExpansion ((B i).val : ℍ → ℂ)`.

## Implementation roadmap

| Stage | Computation and certificate |
| --- | --- |
| 1. Search | PARI enumerates ordinary products at the target level, solves for the requested cusp subspace, chooses leading degrees and inverts a Fourier minor. Both normalizations transform the product coordinates themselves. [Search and JSON protocol](../scripts/cusp_basis/README.md) |
| 2. Identify the forms | Construct each character from its exponent data and each vector from its weighted list of products. Check the cusp constants on the divisors of the level. Conductor-one factors, dilations and corrected weight two have explicit constants. For supported character factors the proof also uses the divisors on which their constants can be nonzero. [Cusp constants](CuspConstants.lean) · [Character factors](DisjointProducts.lean) |
| 3. Certify a basis | Check a left inverse for the selected Fourier minor. For an echelon basis, the increasing leading degrees already prove independence via the triangular determinant theorem. A dimension upper bound gives spanning. The general Cohen–Oesterlé theorem supplies the exact dimension for weights at least two and an executable character kernel. [Triangular proof](Triangular.lean) · [Dimension theorem](../../Dimension/Character/General.lean) · [All-degree denominator proofs](Integral.lean) |
| 4. Cache coefficients | `@[cusp_basis_simps]` emits `B_i` and `B_i_first_coeffs` at each index. The latter checks degrees 0 through 99 and is stored in the imported Lean environment via `eisenstein_cache`. Principal and real quadratic factors use certified character signs, Bernoulli constants, divisor sums and packed integer convolution. The evaluator shares repeated factors and products across vectors. Other coefficient models can supply a checked `@[cusp_basis_prefix]` theorem. [Prefix evaluator](EvaluatePrefix.lean) · [Attribute](Simps.lean) |
| 5. Reconstruct | Read the certified columns. Solve at their leading degrees, including nonmonic pivots, and check the weighted sum in every input row. The resulting definition is the explicit sum of scalar multiples of the basis. The character Sturm theorem gives uniqueness. [Reconstruction](Reconstruction.lean) |

The reconstruction list starts at degree zero and includes the Sturm degree
`⌊k [SL₂(ℤ) : Γ₀(N)] / 12⌋`. Incompatible lists have no corresponding form.
A registered basis prefix or a local theorem about the relevant basis column
can discharge the column checks. Rational product columns also support fresh
evaluation through the requested degree. For larger rational tables, Lean
checks the entire weighted sum as one exact list equality. Symbolic complex
inputs use the same linear combination with a proof for each degree.

For a one-off reconstruction let the result type select the space. The
following declaration generates its own upper triangular basis from one PARI
request and produces the same kind of cached coefficient theorem.

```lean
@[cusp_form_simps] def threeDelta : S := cusp_form_from_coeffs [0, 3]
```

For repeated reconstructions in one space, define the annotated basis once
and pass it with `using B` to reuse its proofs.

## Coverage and extension points

For an exported GP record, the matrix certificate checks cancellation of the full
linear combinations at every singular cusp. The importer can construct the
individual products in their character space for all positive factor weights.
It preserves the GP order in both the coefficient minor and the resulting basis.
The roadmap includes commands for the level-four end-to-end check and the full
catalogue arithmetic check. [Matrix certificates and running times](GP_CERTIFICATION_ROADMAP.md)

The search considers ordinary products in weights at least two. The analytic
proof of membership and the dimension upper bound determine which positive
spaces Lean can complete. The principal-character checker handles rational
sums of dilated conductor-one factors of even weight at least four and the
corrected weight-two factor. For products with character factors of weight at
least three, `cusp_supported_member` keeps the constant of each such factor
as a symbol on the denominator divisors where it can be nonzero. The default
`cusp_basis_member` checks these expressions for cancellation across columns.
The two GP vectors at weight seven, level four, Conrey 3 both use this check.
[Membership and Fourier coefficients](../LevelFourSeven.lean)

Other constructions can use
`(membership := ...)` to prove membership of each generated sum, and the
dimension check accepts an upper bound from the local context. An integral
request also requires rational product coordinates and integer-valued factor
characters. These conditions are checked on the selected product expressions.

At weight three, level eight, Conrey 3, all three PARI products share a
weight-one Eisenstein factor. The other factors are corrected weight-two
series. Lean proves that their weighted constants cancel at denominator
divisors 1 and 8. At divisors 2 and 4 the character forces the common factor
to have zero constant. The weight-one series equals the eta quotient
η(2z)³η(4z)³/(2η(z)²η(8z)²). Multiplying by the corrected weight-two sum
embeds its character space into the one-dimensional cusp space. The Hecke
relations and the eta quotient's first two coefficients then determine its
entire Fourier expansion. The catalogue exposes an unconditional `basis`,
and the live example also certifies its 100 coefficients. [Live tactic example](WeightThreeTests.lean) ·
[Weight-one identification](../LevelEightWeightOne.lean) · [Cancellation proof](../LevelEightThree.lean)

Reducible names for spaces work directly. A `CuspForm (Gamma0 N) k` goal
uses the trivial-character equivalence. At full level, import `Eisenstein.CuspBasis`
and `open scoped MatrixGroups` to write `CuspForm (SL(2, ℤ)) k`,
`CuspForm (SL(2, Z)) k`, or Mathlib's `CuspForm 𝒮ℒ k`.
Use `cusp_basis via e` to transport a
basis to another presentation along a linear equivalence. In that syntax the
normalizations describe the source basis, so preservation of Fourier
coefficients in the target depends on the chosen equivalence.

## Reproduce the checks

The [live benchmark](Benchmarks.lean) times the PARI request and individual Lean proof stages,
checks the four flag combinations on a fixed space, and exercises the coverage limits.
See the [measurements and failure cases](BENCHMARKS.md).

From the package root, run the following with GP available to Lean.

```sh
lake build Eisenstein.CuspBasis.Tests Eisenstein.CuspBasis.NonprincipalTests Eisenstein.CuspBasis.WeightThreeTests Eisenstein.CuspBasis.CharacterIdentificationTests Eisenstein.CuspBasis.CuspConstantsTests Eisenstein.CuspBasis.SimpsTests Eisenstein.CuspBasis.ReconstructionTests Eisenstein.CuspBasis.ReconstructAutoTests
```

The [four-dimensional example](NonprincipalTests.lean) applies both modifiers
to weight 6, level 8, Conrey 5. It generates four 100-term tables and reads
the coefficient −221184 at degree 99 from the first table. Its declaration
raises `maxHeartbeats` for the initial search and proof. Importing an
annotated basis makes the checked coefficient tables available to later proofs.
The [reconstruction tests](ReconstructionTests.lean) include nonunit pivots,
complex inputs, and incompatible coefficient lists. For the external search
alone, run `python3 Eisenstein/scripts/cusp_basis/test_request.py` in an
environment with `gp` on the path.
