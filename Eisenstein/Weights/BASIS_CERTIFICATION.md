# Certifying the PARI cusp bases

Lean certifies a GP basis by proving that each product sum belongs to `cuspFormsWithCharacter k χ`, verifying a nonsingular minor of the Fourier coefficients of those same sums, and bounding the dimension by the number of vectors. The coefficient calculation can proceed while membership is open. [Basis constructors](../Tactic/Basis.lean)

## What the current catalogue proves

The 1,280 folders cover weights 3–12 and every Conrey character at levels 1–20. Each folder proves `arithmeticDimension`, which evaluates the executable Cohen–Oesterlé expression `cuspDim`. For weights at least two, `CharacterDimension.finrank_eq_cuspDim` identifies that number with the analytic dimension. [Dimension theorem](../../Dimension/Character/General.lean) · [PARI search](../scripts/eisenstein_product_basis.gp)

| Spaces | Strongest generated basis declaration | What the caller still has to prove |
| ---: | --- | --- |
| 659 | `basis` on `Fin 0` | Complete |
| 4 | `basis` in positive dimension, at `(k,N,a) = (12,1,1), (8,2,1), (7,4,3), (3,8,3)` | Complete |
| 1 | `basisOfMembership` at `(3,7,6)` | The displayed sum belongs to the cusp space with character 6. Lean already proves its first coefficient is one and the dimension is at most one. |
| 139 | `basisOfCertificates` with `dimensionUpper` | Cuspidal membership and the Fourier minor identity |
| 477 | `basisOfCertificates` with an `hformula` argument | Cuspidal membership and the Fourier minor identity. Supply the dimension theorem for `hformula`. |

Each completed positive-dimensional example exposes a `basis_apply` lemma identifying its entries with the original GP functions. The generator still groups vectors in `Basis/Forms.lean` and emits no per-vector 100-coefficient theorems. [Weight-twelve basis](12/Levels/1/Characters/1/Basis/Basis.lean) · [Weight-eight basis](8/Levels/2/Characters/1/Basis/Basis.lean) · [Weight-seven basis](7/Levels/4/Characters/3/Basis/Basis.lean) · [Weight-three basis](3/Levels/8/Characters/3/Basis/Basis.lean)

At weight seven, level four, the corrected weight-two factors of indices two and four multiply the same weight-five character series in different GP columns. For each divisor of four, Lean keeps the constant of a character series as a symbol wherever it can be nonzero. The scalar multiplying that symbol cancels in each vector. At Fourier degrees one and two the two vectors have coefficient pairs `(2,4)` and `(4,−112)`; the generated basis checks GP's inverse against these entries. [Proof for both vectors](../LevelFourSeven.lean) · [Symbolic cusp constants](../CuspBasis/SupportedBoundary.lean)

## What counts as a basis element

The export contains 7,237 used product columns and 5,507 basis vectors. A vector is an entire column of the GP **coordinate matrix**. Of the 5,507 vectors, 5,503 use two or more products. The other four are scalar multiples of one product, and each involves a factor of weight one or two. For example, the level-one weight-twelve vector is `(200/3) • (F₄ * F₈) − 147 • (F₆ * F₆)` in PARI's normalization. Both summands have nonzero constant term at infinity. Their constants cancel in the displayed combination. [Generated expression](12/Levels/1/Characters/1/Basis/Forms.lean) · [Proof of cancellation and membership](../LevelOneDelta.lean)

The single-product constructor corresponding to `CuspFormProduct` is `productCuspForm`, or `productCuspFormAtCharacter` for a named target character. It takes indexed factors of weights at least three and a proof that the product vanishes at every cusp. For a **linear combination**, `cuspFormOfProductSum` takes bundled modular products, checks their target character and tests vanishing for the sum. The generator currently proves `IsLevelModular` on Γ₁(N) for 5,643 product columns and 2,210 vectors. That certificate supplies a modular realization. Using it for a catalogue vector still requires identifying the diamond character and proving cancellation at every cusp. [Single-product constructors](../Tactic/CuspProduct.lean) · [Sum constructor and example](../CuspProduct/README.md#linear-combinations) · [Generated modularity proofs](../Tactic/ProductModularity.lean)

All 7,237 used columns have `p = 1`, the ordinary product case covered by the convolution theorem. A larger search can return a split-prime Hecke translate. Lean identifies that column with the normalized Hecke operator on the bundled product and computes its coefficients and cusp constants. [GP column search](../scripts/eisenstein_product_basis.gp) · [Ordinary products](../Tactic/ProductCoefficient.lean) · [Hecke columns](../CuspBasis/HeckeColumn.lean)

## Target layout for each weight, level and character

| File | Public interface |
| --- | --- |
| `Product<i>.lean` | Keep reusable summands and their one-based GP column identifiers, including gaps. |
| `Form<j>.lean`, one per GP basis vector | Define the exact weighted sum `formj`. Bundle `cuspFormj : cuspFormsWithCharacter k χ` with a simp lemma identifying its underlying function with `formj`. Store a named exact table and prove `@[eta_simps, eisenstein_cache] theorem formj_first_coeffs : first_coeffs 100 formj = …`. |
| `Basis/Forms.lean` | Import the element files and expose the ordered family. Lean index `0 : Fin d` denotes GP vector 1. |
| `Basis/Basis.lean` | Define a hypothesis-free `basis : Module.Basis (Fin d) ℂ (cuspFormsWithCharacter k χ)` by tactic. Use `@[eta_simps]` on a constructor whose entries simplify to the named bundled forms, so `basis_0 : basis 0 = cuspForm1`, etc. For dimension zero, use the empty basis. |

`first_coeffs 100` covers degrees **0 through 99**. The existing `@[eta_simps]` accepts a concrete or reducible named list and generates `formj_coeff_0` through `formj_coeff_99` as simp lemmas. Registering the same prefix theorem with `@[eisenstein_cache]` lets later proofs read an entry, take a shorter prefix or reuse terms when extending the table. Exact integer or cyclotomic data can be executable even though the analytic Lean basis over ℂ is defined `noncomputable`. [Entry attribute](../../WeightTwoCusps/Tactic/EtaSimps.lean) · [Prefix cache](../Tactic/PrefixCache.lean)

## Work that can proceed now

1. **Generate the per-vector files and coefficient data.** Extend the GP export to compute each complete sum through degree `max(99, sturm_bound + 3)`, compare it with `mfcoefs` in the same cyclotomic embedding and emit the exact coefficients. The export stores product coefficients at the pivot degrees, cusp constants, coordinates, the pivot minor and its inverse. The Python generator puts all vectors of a space in one file. Preserve the existing family order and imports when splitting it. [Exporter](../scripts/export_product_bases.gp) · [Generator](../scripts/generate_weights.py)
2. **Prove and cache the prefixes in Lean.** Reuse factor and product prefixes, then apply `qExpansion_productCombination` to take their weighted sum coefficient by coefficient. Start with rationals. For general characters, certify arithmetic in the common power basis modulo the cyclotomic polynomial and use the specified complex embedding. A GP table supplies the expected right-hand side. Analyticity at infinity and finite arithmetic suffice to prove the equality for the actual function. [Combination identity](../ProductBasisForm.lean) · [Product coefficients](../Tactic/ProductCoefficient.lean) · [Prefix evaluation](../Tactic/Coefficient.lean)
3. **Discharge the independence certificate from the cache.** Form the matrix `A[t,j]` from the coefficient of `formj` at `degrees t`. Check `dual * A = 1` in exact arithmetic. This proves `hdual` before membership is available and gives linear independence in the cusp space once the vectors are bundled. Once spanning is proved, multiplying the selected coefficient vector of any cusp form by `dual` also gives its basis coordinates. The largest exported pivot degree is **31** and the largest exported Sturm bound is **36**, so one 100-term table per vector covers every current minor. Extend the precision for any future pivot outside the table. [GP minor selection](../scripts/export_product_bases.gp) · [Lean left-inverse argument](../Tactic/Basis.lean)
4. **Certify membership of the full sums.** Carry the diamond eigencharacter from each factor to the product at level N. The all-weight factor constructor realizes every parity-compatible primitive pair, at every admissible dilation. It includes the conductor-one weight-two correction. [Factor coverage](../CuspBasis/GP_CERTIFICATION_ROADMAP.md#factor-coverage) For a bundled character form, evaluate the weighted sum of product constants at representatives of all singular cusps and prove it is zero. A second route is a Lean Sturm comparison with an independently bundled cusp form of the right character, as at weight eight, level two. This route requires modularity on both sides and equality of their coefficients through the applicable bound. [Character boundary map and its kernel](../../Dimension/Character/BoundaryValues.lean) · [Product constants](../CuspProduct/Vanishing.lean) · [Sturm comparison](../LevelTwoEight.lean)
5. **Assemble unconditional bases.** Feed the named membership, Fourier minor and dimension proofs to `eisenstein_basis`. The weight-seven, level-four certificate shows the complete argument for two vectors. The generated weight-three, level-seven, character-6 declaration still takes a membership proof. Its remaining boundary check is at the cusp zero. [Two-vector basis](7/Levels/4/Characters/3/Basis/Basis.lean) · [Low-weight calculation](../LevelSevenThree.lean)

## Checked example at weight 8 and level 2

The principal-character vector in this folder equals η(z)⁸η(2z)⁸. The example uses that proved identity to certify an executable integer table for the GP expression, reads degree 99 by its generated simp lemma, and reuses degree 1 to prove the inverse-minor identity. The basis tactic then uses the existing cuspidality theorem and upper bound. Registering the equality to the named vector before applying `eta_simps` gives the bundled entry lemma `basis_0`. [Product sum and eta identity](../LevelTwoEight.lean) · [Existing basis inputs](8/Levels/2/Characters/1/Basis/Basis.lean)

<details>
<summary>Lean example with the complete coefficient table</summary>

```lean
import Eisenstein.Weights.«8».Levels.«2».Characters.«1».Basis.Basis
import WeightTwoCusps.Tactic.EtaSimps
import WeightTwoCusps.Tactic.EtaCoefficient
import Eisenstein.Tactic.Coefficient

open WeightTwoCusps UpperHalfPlane
open WeightTwoCusps.Eisenstein.Weight8.Level2.Char1

namespace CatalogueExample

def coefficients100 : List ℤ := [
    0, 1, -8, 12, 64, -210, -96, 1016, -512, -2043,
    1680, 1092, 768, 1382, -8128, -2520, 4096, 14706, 16344, -39940,
    -13440, 12192, -8736, 68712, -6144, -34025, -11056, -50760, 65024, -102570,
    20160, 227552, -32768, 13104, -117648, -213360, -130752, 160526, 319520, 16584,
    107520, 10842, -97536, -630748, 69888, 429030, -549696, 472656, 49152, 208713,
    272200, 176472, 88448, -1494018, 406080, -229320, -520192, -479280, 820560, 2640660,
    -161280, 827702, -1820416, -2075688, 262144, -290220, -104832, -126004, 941184, 824544,
    1706880, -1414728, 1046016, 980282, -1284208, -408300, -2556160, 1109472, -132672, -3566800,
    -860160, 3858921, -86736, 5672892, 780288, -3088260, 5045984, -1230840, -559104, -11951190,
    -3432240, 1404112, 4397568, 2730624, -3781248, 8387400, -393216, 8682146, -1669704, -2230956]

@[eta_simps, eisenstein_cache] theorem form1_first_coeffs :
    first_coeffs 100 form1 = coefficients100.map (fun a ↦ (a : ℂ)) := by
  rw [← bundled_form]
  change first_coeffs 100 (etaQuotientCuspForm 2 (fun _ ↦ 8) (k := 8)) = _
  unfold coefficients100
  eta_coeff

example : (qExpansion 1 form1).coeff 99 = -2230956 := by
  simpa only [Int.cast_neg, Int.cast_ofNat] using form1_coeff_99

example : (qExpansion 1 form1).coeff 2 = -8 := by
  eisenstein_coeff [coefficients100]

private theorem dualFromTable (i j : Fin 1) :
    ∑ t : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) i t * (qExpansion 1 (forms j)).coeff 1 =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) i j := by
  fin_cases i
  fin_cases j
  simp [forms, Matrix.one_apply]

noncomputable def basis :
    Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter 8 (1 : DirichletCharacter ℂ 2)) := by
  have hm := cuspidal
  have hd := dualFromTable
  have hb := dimensionUpper
  eisenstein_basis forms, (fun _ : Fin 1 ↦ 1), (1 : Matrix (Fin 1) (Fin 1) ℂ)

@[simp] theorem coe_basis :
    (basis : Fin 1 → cuspFormsWithCharacter 8 (1 : DirichletCharacter ℂ 2)) = ![cuspForm] := by
  funext j
  apply Subtype.ext
  apply DFunLike.ext'
  calc
    _ = forms j := WeightTwoCusps.Eisenstein.productBasisOfDualBound_apply
      forms (fun _ ↦ 1) 1 cuspidal dualFromTable dimensionUpper j
    _ = _ := by
      fin_cases j
      exact bundled_form.symm

attribute [eta_simps] basis

example : basis 0 = cuspForm := basis_0
end CatalogueExample
```

</details>
