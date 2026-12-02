module

public import Eisenstein.Weights.«8».Levels.«2».Characters.«1».Basis.Forms
public import Eisenstein.Tactic.ProductCoefficient
public import Eisenstein.Tactic.Tables
public import WeightTwoCusps.Tactic.EtaCoefficient
public import Dimension.Gamma_1.Index
public import Dimension.Character.Space

/-! # The weight-eight Eisenstein product at level two

The product column agrees with η(z)⁸η(2z)⁸ through the level-two Sturm bound.
The eta-quotient constructor certifies its vanishing at every cusp.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein.Weight8.Level2.Char1

open UpperHalfPlane CongruenceSubgroup TauCeti.EisensteinSeries
open scoped MatrixGroups ModularForm

private abbrev U := (1 : DirichletCharacter ℂ 1)

private abbrev F (k t : ℕ) (hk : 3 ≤ (k : ℤ)) (ht : t * (1 * 1) ∣ 2) :=
  normalizedCharEisensteinSeriesMFRaise (N := 2) (k := k) U U t hk ht

private abbrev H : ModularForm (Gamma1 2) 2 :=
  (-1 / 24 : ℂ) • ModularForm.restrict (Gamma1_map_le_Gamma0_map 2) (correctedE2 2)

private def combination : ModularForm (Gamma1 2) 8 :=
  (43 : ℂ) • ModularForm.mcast (b := 8) (by decide) (H.mul (F 6 1 (by decide) (by decide))) +
    ((-64 : ℂ) • ModularForm.mcast (b := 8) (by decide) (H.mul (F 6 2 (by decide) (by decide))) +
    (-100 : ℂ) • ModularForm.mcast (b := 8) (by decide)
      ((F 4 1 (by decide) (by decide)).mul (F 4 1 (by decide) (by decide))))

private theorem factor_high (k t : ℕ+) (hk : 3 ≤ ((k : ℕ) : ℤ)) (he : Even (k : ℕ))
    (ht : (t : ℕ) * (1 * 1) ∣ 2) : productFactor k U U t = (F k t hk ht : ℍ → ℂ) := by
  have hp : U (-1) * U (-1) = (-1 : ℂ) ^ (k : ℕ) := by
    rw [MulChar.one_apply isUnit_one.neg, one_mul, he.neg_one_pow]
  rw [productFactor, ite_eq_right (by omega), dite_eq_left hp]
  exact series_eq_raised k t U U hk ht hp DirichletCharacter.isPrimitive_one_level_one

private theorem coe_combination : (combination : ℍ → ℂ) = form1 := by
  have hc : productFactor 2 U U 2 = (H : ℍ → ℂ) := by
    simp only [productFactor, show ((2 : ℕ+) : ℕ) = 2 from rfl, and_self, ite_true]
    rfl
  unfold form1 product1 product2 product3
  rw [hc, factor_high 6 1 (by decide) (by decide) (by decide),
    factor_high 6 2 (by decide) (by decide) (by decide),
    factor_high 4 1 (by decide) (by decide) (by decide)]
  simp only [productCombination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, productColumn_one]
  rfl

def etaWitness : CuspForm (Gamma0 2) 8 := etaQuotientCuspForm 2 (fun _ ↦ 8)

/-- The eta witness in the trivial-character subspace. -/
def cuspForm : cuspFormsWithCharacter 8 (1 : DirichletCharacter ℂ 2) := by
  refine ⟨CuspForm.restrict (Gamma1_map_le_Gamma0_map 2) etaWitness, ?_⟩
  have h : (1 : DirichletCharacter ℂ 2).toUnitHom = 1 := by ext u; simp
  change _ ∈ cuspFormCharSpace 8 (1 : DirichletCharacter ℂ 2).toUnitHom
  rw [h]
  exact TauCeti.restrict_mem_cuspFormCharSpace_one etaWitness

theorem eta_prefix : first_coeffs 3 (cuspForm.val : ℍ → ℂ) = [0, 1, -8] := by
  change first_coeffs 3 (etaQuotientCuspForm 2 (fun _ ↦ 8) (k := 8)) = _
  eta_coeff

theorem normalized : (qExpansion 1 (cuspForm.val : ℍ → ℂ)).coeff 1 = 1 := by
  exact (coeff_of_prefix eta_prefix 1 (by decide)).trans (by norm_num)

private theorem checked_coefficients (i : ℕ) (hi : i ≤ 2) :
    (qExpansion 1 (cuspForm.val : ℍ → ℂ)).coeff i = (qExpansion 1 form1).coeff i := by
  interval_cases i
  · trans 0
    · exact (coeff_of_prefix eta_prefix 0 (by decide)).trans (by norm_num)
    · symm
      eisenstein_product_coeff [form1, product1, product2, product3]
  · trans 1
    · exact normalized
    · symm
      eisenstein_product_coeff [form1, product1, product2, product3]
  · trans -8
    · exact (coeff_of_prefix eta_prefix 2 (by decide)).trans (by norm_num)
    · symm
      eisenstein_product_coeff [form1, product1, product2, product3]

/-- The Fourier comparison through the Sturm bound identifies the cusp form with the GP column. -/
theorem bundled_form : (cuspForm.val : ℍ → ℂ) = form1 := by
  have hi : (Gamma1 2).index = 3 := by
    have h := (CongruenceIndex.index_Gamma1_eq_prime_product 2).trans
      (show (2 : ℚ) ^ 2 * ∏ p ∈ (2 : ℕ).primeFactors, (1 - 1 / (p : ℚ) ^ 2) = 3
        by decide +kernel)
    exact_mod_cast h
  have hc : Nat.card (𝒮ℒ ⧸ (Gamma1 2 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) =
      (Gamma1 2).index := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
      MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
      Subgroup.relIndex_top_right]
  have hcoe : (CuspForm.toModularFormₗ cuspForm.val : ℍ → ℂ) = (cuspForm.val : ℍ → ℂ) :=
    funext (CuspForm.toModularFormₗ_apply _)
  have he : CuspForm.toModularFormₗ cuspForm.val = combination := by
    apply TauCeti.ModularForm.eq_of_sturm_bound
    intro i h
    rw [hc, hi] at h
    simpa only [strictWidthInfty_Gamma1, ← coe_combination, hcoe] using
      checked_coefficients i (by omega)
  exact hcoe.symm.trans ((congrArg DFunLike.coe he).trans coe_combination)

end WeightTwoCusps.Eisenstein.Weight8.Level2.Char1
