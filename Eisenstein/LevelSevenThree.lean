module

public import Eisenstein.Tactic.ProductCoefficient
public import Eisenstein.Weights.«3».Levels.«7».Characters.«6».Basis.Forms

/-! # The degree-one coefficient of the weight-three product expression at level seven

The weight-one factors use the conjugate sextic characters with Conrey labels 3 and 5.
Their constants enter the convolution at degree one. The cubic-character factors of weight
two have zero constant and first coefficient one. The primitive-pair theorem bundles all
four factors. The catalogue membership certificate also needs the boundary at zero.
-/

public section

namespace WeightTwoCusps.Eisenstein.Weight3.Level7.Char6

open UpperHalfPlane Filter
open scoped Topology Manifold
open Conrey.Level7

set_option maxHeartbeats 400000 in
-- The two sextic Bernoulli sums are evaluated over all seven residues.
/-- At infinity the constant term of each product is zero. -/
theorem coeff_zero : (qExpansion 1 form1).coeff 0 = 0 := by
  eisenstein_product_coeff [form1, product2, product3, Char3.apply_table, Char5.apply_table] parity
    [Char3.at_neg_one, Char5.at_neg_one, Char2.at_neg_one, Char4.at_neg_one]

set_option maxHeartbeats 400000 in
-- The two sextic Bernoulli sums are evaluated over all seven residues.
/-- The nonzero pivot of the GP basis is also a coefficient of the actual product sum. -/
theorem coeff_one : (qExpansion 1 form1).coeff 1 = 1 := by
  eisenstein_product_coeff [form1, product2, product3, Char3.apply_table, Char5.apply_table] parity
    [Char3.at_neg_one, Char5.at_neg_one, Char2.at_neg_one, Char4.at_neg_one]

private theorem factorLimit (k : ℕ+) (χ : DirichletCharacter ℂ 7)
    (hχ : χ (-1) = (-1 : ℂ) ^ (k : ℕ)) :
    Tendsto (productFactor k levelOneCharacter χ 1) atImInfty
      (𝓝 (constantTerm k χ levelOneCharacter)) := by
  have hp : χ (-1) * levelOneCharacter (-1) = (-1 : ℂ) ^ (k : ℕ) := by
    rw [MulChar.one_apply isUnit_one.neg, mul_one, hχ]
  simpa [productFactor, hp] using
    tendsto_atImInfty_of_hasSum_qExpansion one_pos (hasSum_series k χ levelOneCharacter 1 hp)

private theorem columnZero (χ ψ : DirichletCharacter ℂ 7) (ho : χ (-1) = -1)
    (he : ψ (-1) = 1) : IsZeroAtImInfty (productColumn 3 1
      (productFactor 1 levelOneCharacter χ 1) (productFactor 2 levelOneCharacter ψ 1)) := by
  have hχ := factorLimit 1 χ (by simpa using ho)
  have hψ := factorLimit 2 ψ (by norm_num; exact he)
  rw [productColumn_one]
  change Tendsto (fun z ↦ productFactor 1 levelOneCharacter χ 1 z *
    productFactor 2 levelOneCharacter ψ 1 z) atImInfty (𝓝 0)
  simpa [constantTerm] using hχ.mul hψ

/-- The analytic function tends to zero at the cusp infinity. -/
theorem isZeroAtImInfty_form1 : IsZeroAtImInfty form1 := by
  have h₂ : Tendsto product2 atImInfty (𝓝 0) :=
    columnZero _ _ Char3.at_neg_one Char2.at_neg_one
  have h₃ : Tendsto product3 atImInfty (𝓝 0) :=
    columnZero _ _ Char5.at_neg_one Char4.at_neg_one
  have hf : form1 = fun z ↦ (cyclotomicValue 6 [7, -35] / 9) * product2 z +
      (cyclotomicValue 6 [-28, 35] / 9) * product3 z := by
    ext z
    simp [form1, productCombination, smul_eq_mul]
  rw [hf]
  change Tendsto _ atImInfty (𝓝 0)
  simpa only [mul_zero, add_zero] using
    (h₂.const_mul (cyclotomicValue 6 [7, -35] / 9)).add
      (h₃.const_mul (cyclotomicValue 6 [-28, 35] / 9))

private theorem factorHolo (k : ℕ+) (χ : DirichletCharacter ℂ 7)
    (hχ : χ (-1) = (-1 : ℂ) ^ (k : ℕ)) :
    MDiff (productFactor k levelOneCharacter χ 1) := by
  have hp : χ (-1) * levelOneCharacter (-1) = (-1 : ℂ) ^ (k : ℕ) := by
    rw [MulChar.one_apply isUnit_one.neg, mul_one, hχ]
  simpa [productFactor, hp] using mdifferentiable_series k χ levelOneCharacter 1 hp

private theorem columnHolo (χ ψ : DirichletCharacter ℂ 7) (ho : χ (-1) = -1)
    (he : ψ (-1) = 1) : MDiff (productColumn 3 1
      (productFactor 1 levelOneCharacter χ 1) (productFactor 2 levelOneCharacter ψ 1)) := by
  have hχ := factorHolo 1 χ (by simpa using ho)
  have hψ := factorHolo 2 ψ (by norm_num; exact he)
  rw [productColumn_one]
  exact hχ.mul hψ

/-- The product sum is holomorphic on the upper half plane. -/
theorem mdifferentiable_form1 : MDiff form1 := by
  have h₂ : MDiff product2 := columnHolo _ _ Char3.at_neg_one Char2.at_neg_one
  have h₃ : MDiff product3 := columnHolo _ _ Char5.at_neg_one Char4.at_neg_one
  simp only [form1, productCombination, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  exact (h₂.const_smul _).add (h₃.const_smul _)

end WeightTwoCusps.Eisenstein.Weight3.Level7.Char6
