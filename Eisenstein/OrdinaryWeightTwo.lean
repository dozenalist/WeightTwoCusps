module

public import Eisenstein.CuspProduct.Corrected
public import Eisenstein.FactorDilation
public import TauCeti.NumberTheory.ModularForms.Twist.Basic

/-! # Weight-two factors with equal characters

Twisting the corrected weight-two form of level `M > 1` by a character
modulo `M` kills the correction at every multiple of `M`. The resulting
ordinary Eisenstein factor has nebentypus the square of the raised character.
-/

@[expose] public noncomputable section

open scoped ModularForm MatrixGroups
open CongruenceSubgroup DirichletCharacter UpperHalfPlane
open TauCeti.EisensteinSeries

namespace WeightTwoCusps.Eisenstein

variable {M N : ℕ} [NeZero M] [NeZero N] (ψ : DirichletCharacter ℂ M)

omit [NeZero M] in
private theorem twistedDivisorSum_one_self (n : ℕ) :
    twistedDivisorSum 1 ψ ψ n = ψ n * (ArithmeticFunction.sigma 1 n : ℂ) := by
  rw [twistedDivisorSum_apply, ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [pow_one, ← map_mul, ← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]

omit [NeZero M] in
/-- The pair `(ψ,ψ)` has compatible weight-two parity for every character. -/
theorem sameCharacter_parity_two : ψ (-1) * ψ (-1) = (-1 : ℂ) ^ (2 : ℕ) := by
  rw [← map_mul]
  norm_num

variable (hN : M * M ∣ N)

/-- The undilated ordinary GP weight-two factor of an equal character pair,
realized at any multiple of the square of the character modulus. -/
def sameCharacterWeightTwo :
    modFormCharSpace 2 ((ψ.changeLevel (dvd_of_mul_right_dvd hN)) ^ 2).toUnitHom := by
  let f := correctedE2AtGamma1 M M (dvd_refl _)
  refine ⟨(-1 / 24 : ℂ) • ModularForm.twist ψ hN hN f, Submodule.smul_mem _ _ ?_⟩
  have h := ModularForm.twist_mem_modFormCharSpace ψ hN hN
    (correctedE2AtGamma1_mem_charSpace M (dvd_refl M))
  convert h using 2
  ext u
  simp [pow_two, DirichletCharacter.changeLevel, MulChar.toUnitHom]

omit [NeZero N] in
/-- The `n`th coefficient is `ψ(n) σ₁(n)`, including its zero constant
when the modulus exceeds one. -/
theorem sameCharacterWeightTwo_coeff (hM : 1 < M) (n : ℕ) :
    (qExpansion 1 (sameCharacterWeightTwo ψ hN).val).coeff n = fourierCoeff 2 ψ ψ 1 n := by
  have hM' : M ≠ 1 := by omega
  let : Nontrivial (ZMod M) := ZMod.nontrivial_iff.mpr hM'
  change (qExpansion 1 ((-1 / 24 : ℂ) •
    (ModularForm.twist ψ hN hN (correctedE2AtGamma1 M M (dvd_refl M)) : ℍ → ℂ))).coeff n = _
  rw [ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, smul_eq_mul, ModularForm.qExpansion_twist_coeff,
    coe_correctedE2AtGamma1, qExpansion_coeff_correctedE2]
  by_cases hn : n = 0
  · simp [hn, constantTerm, hM', MulChar.map_nonunit ψ not_isUnit_zero]
  · simp only [hn, ↓reduceIte, fourierCoeff, PNat.val_ofNat, one_dvd, Nat.div_one]
    rw [show (2 - 1 : ℕ) = 1 from rfl, twistedDivisorSum_one_self]
    by_cases hd : M ∣ n
    · have hz : (n : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
      simp [hz, MulChar.map_nonunit ψ not_isUnit_zero]
    · rw [ite_eq_right hd]
      ring

/-- Function-level identification with the original GP coefficient convention. -/
theorem sameCharacterWeightTwo_coe (hM : 1 < M) :
    ((sameCharacterWeightTwo ψ hN).val : ℍ → ℂ) = productFactor 2 ψ ψ 1 := by
  have hM' : M ≠ 1 := by omega
  rw [productFactor, ite_eq_right (by simp [hM'])]
  split
  · funext z
    have h := ModularForm.hasSum_qExpansion (sameCharacterWeightTwo ψ hN).val one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N) z
    simp_rw [sameCharacterWeightTwo_coeff ψ hN hM] at h
    exact h.unique (hasSum_series 2 ψ ψ 1 (sameCharacter_parity_two ψ) z)
  · rename_i h
    exact False.elim (h (sameCharacter_parity_two ψ))

omit [NeZero N] in
/-- Every dilation of the equal-character factor at an admissible target level. -/
theorem dilated_sameCharacterWeightTwo_coe (hM : 1 < M) (t : ℕ+)
    (ht : (t : ℕ) * (M * M) ∣ N) :
    ((dilatedCharacterForm t ht (sameCharacterWeightTwo ψ (dvd_refl (M * M)))).val : ℍ → ℂ) =
      productFactor 2 ψ ψ t :=
  dilatedCharacterForm_coe_productFactor 2 ψ ψ (by simp [show M ≠ 1 by omega])
    (sameCharacter_parity_two ψ) _ (sameCharacterWeightTwo_coe ψ _ hM) t ht

open ModularForm Matrix.SpecialLinearGroup Filter
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped Topology

/-- A finite formula for the boundary of the twist. For each translate,
`δ a` represents its reduced cusp and `U a` records the upper triangular
factor. All entries can be checked before evaluating the character sum. -/
theorem constantTermAt_sameCharacterWeightTwo (γ : SL(2, ℤ))
    (δ : ZMod M → SL(2, ℤ)) (U : ZMod M → GL (Fin 2) ℝ)
    (hred : ∀ a, upperRightHom ((a.val : ℝ) / M) * mapGL ℝ γ = mapGL ℝ (δ a) * U a)
    (hu : ∀ a, U a 1 0 = 0) (hdet : ∀ a, ((U a).det : ℝ) = 1) :
    constantTermAt γ (sameCharacterWeightTwo ψ hN).val =
      (-1 / 24 : ℂ) * ((M : ℂ)⁻¹ * ∑ a : ZMod M, ZMod.dft (ψ : ZMod M → ℂ) a *
        ((1 - (Int.gcd ((δ a) 1 0) M : ℂ) ^ 2 / M) * ((U a) 1 1 : ℂ) ^ (-2 : ℤ))) := by
  change constantTermAt γ ((-1 / 24 : ℂ) • ModularForm.twist ψ hN hN
    (correctedE2AtGamma1 M M (dvd_refl M))) = _
  let f := correctedE2AtGamma1 M M (dvd_refl M)
  have ht : ModularForm.twist ψ hN hN f =
      (M : ℂ)⁻¹ • ∑ a : ZMod M, ZMod.dft (ψ : ZMod M → ℂ) a •
      ModularForm.restrict (TauCeti.Gamma1_map_le_conjAct_upperRightHom hN hN (a.val : ℤ))
        (ModularForm.translate f (upperRightHom (((a.val : ℤ) : ℝ) / M))) := by
    ext z
    simp only [ModularForm.twist_apply, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, coe_restrict, coe_translate,
      TauCeti.ModularForm.slash_upperRightHom_apply, Int.cast_natCast]
  rw [ht, map_smul, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply tendsto_nhds_unique (tendsto_translate_constantTermAt γ _)
  rw [coe_translate, coe_restrict, coe_translate,
    coe_correctedE2AtGamma1, ← SlashAction.slash_mul, Int.cast_natCast, hred]
  have hpos : 0 < ((U a : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hdet]
    norm_num
  have hl := TauCeti.tendsto_slash_atImInfty_of_upperTriangular 2 (U a) (hu a)
    (tendsto_correctedE2_slash_atImInfty M (δ a))
  simpa only [← SlashAction.slash_mul, σ_eq_refl_of_det_pos hpos, ContinuousAlgEquiv.refl_apply,
    hdet, abs_one, Complex.ofReal_one, one_zpow, mul_one] using hl

end WeightTwoCusps.Eisenstein
