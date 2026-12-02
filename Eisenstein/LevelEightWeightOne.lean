module

public import Eisenstein.LevelEightWeightOneEta
public import Eisenstein.LevelEightWeightOneDimension
public import Eisenstein.WeightOneHecke
public import Eisenstein.FactorDilation
public import Eisenstein.CuspBasis.MembershipAttribute

/-! The normalized level-eight eta quotient realizes PARI's weight-one factor. -/

@[expose] public noncomputable section

open UpperHalfPlane DirichletCharacter

namespace WeightTwoCusps.Eisenstein.Weight3.Level8.Char3

open Conrey.Level8.Char3 (character)
local notation "unitChar" => Conrey.Level1.Char1.character

/-- PARI's weight-one factor agrees with a modular form on the whole upper half-plane. -/
theorem etaSeed_eq_weightOneFactor : (etaSeed.val : ℍ → ℂ) = weightOneFactor := by
  have hp : character (-1) * unitChar (-1) = (-1 : ℂ) ^ ((1 : ℕ+) : ℕ) := by
    rw [Conrey.Level8.Char3.at_neg_one, Conrey.Level1.Char1.at_neg_one]; norm_num
  have hzero : constantTerm 1 character unitChar = 1 / 2 := by
    rw [← fourierCoeff_zero 1 character unitChar 1,
      ← qExpansion_productFactor_coeff 1 unitChar character 1 (by decide) hp]
    eisenstein_product_coeff [Conrey.Level8.Char3.apply_table]
      parity [Conrey.Level8.Char3.at_neg_one]
  have hne : etaSeed ≠ 0 := by
    intro h
    have he := etaSeed_one
    simp [h, UpperHalfPlane.qExpansion_zero] at he
  have hcoef (n : ℕ) :
      (qExpansion 1 etaSeed.val).coeff n = fourierCoeff 1 character unitChar 1 n := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [etaSeed_zero, fourierCoeff_zero, hzero]
    · rw [fourierCoeff_one_swap, fourierCoeff]
      simpa [hn] using weightOne_coeff_of_spans character etaSeed
        (fun f ↦ weightOne_proportional f etaSeed hne) (by rw [etaSeed_zero]; norm_num)
        etaSeed_one hn
  change _ = productFactor 1 unitChar character 1
  simp only [productFactor, show ((1 : ℕ+) : ℕ) ≠ 2 by decide, false_and, ite_false, hp, dite_true]
  funext z
  have hs := ModularForm.hasSum_qExpansion etaSeed.val one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 8) z
  simp_rw [hcoef] at hs
  exact hs.unique (hasSum_series 1 character unitChar 1 hp z)

/-- Every admissible GP dilation of this weight-one factor carries the induced character. -/
theorem dilated_etaSeed_eq_weightOneFactor {N : ℕ} (t : ℕ+) (hN : (t : ℕ) * 8 ∣ N) :
    ((dilatedCharacterForm t hN etaSeed).val : ℍ → ℂ) = productFactor 1 unitChar character t := by
  exact dilatedCharacterForm_coe_productFactor 1 unitChar character (by decide)
    (by rw [Conrey.Level8.Char3.at_neg_one, Conrey.Level1.Char1.at_neg_one]; norm_num)
    etaSeed etaSeed_eq_weightOneFactor t hN

theorem dilated_etaSeed_eq_weightOneFactor_swap {N : ℕ} (t : ℕ+) (hN : (t : ℕ) * 8 ∣ N) :
    ((dilatedCharacterForm t hN etaSeed).val : ℍ → ℂ) = productFactor 1 character unitChar t :=
  (dilated_etaSeed_eq_weightOneFactor t hN).trans (productFactor_one_swap unitChar character t)

open Filter WeightTwoCusps.EtaQuotient
open scoped MatrixGroups Topology ModularForm

/-- The matrices for the cusps zero and infinity cover the singular cusps. -/
theorem singularCuspCoverage : CoversSingularCusps Conrey.Level8.Char3.kernel
    (![ModularGroup.S, 1] : Fin 2 → SL(2, ℤ)) := by
  unfold CoversSingularCusps
  decide +kernel

/-- Constant at the cusp zero. The inversion scalar is a finite product over 1, 2, 4, 8. -/
theorem etaSeed_constant_S : ModularForm.constantTermAt ModularGroup.S etaSeed.val =
    (1 / 2 : ℂ) * inversionConstant 8 etaExponents := by
  change ModularForm.constantTermAt ModularGroup.S ((1 / 2 : ℂ) • seedMF) = _
  rw [map_smul, smul_eq_mul]
  congr 1
  apply tendsto_nhds_unique (ModularForm.tendsto_translate_constantTermAt ModularGroup.S seedMF)
  rw [ModularForm.coe_translate]
  change Tendsto (etaFun ∣[(1 : ℤ)] ModularGroup.S) atImInfty _
  rw [slash_S wt]
  have h := (tendsto_one_of_infinitySum_eq_zero (r := reflect 8 etaExponents)
    (by rw [infinitySum_reflect]; decide +kernel)).comp
      (Eta.tendsto_dilate_atImInfty (1 / 8) (by norm_num))
  have hr : Tendsto (reciprocalProduct 8 etaExponents) atImInfty (𝓝 1) :=
    h.congr (fun z ↦ (reciprocalProduct_eq_reflect_dilate (by decide) etaExponents z).symm)
  simpa only [Pi.smul_def, smul_eq_mul, mul_one] using
    hr.const_smul (inversionConstant 8 etaExponents)

theorem etaSeed_constant_one : ModularForm.constantTermAt 1 etaSeed.val = 1 / 2 := by
  change ModularForm.constantTermAt 1 ((1 / 2 : ℂ) • seedMF) = _
  rw [map_smul, smul_eq_mul, ModularForm.constantTermAt_eq_valueAtInfty, ModularForm.coe_translate,
    map_one, SlashAction.slash_one]
  change (1 / 2 : ℂ) * limUnder atImInfty (etaQuotient 8 etaExponents) = _
  rw [(tendsto_one_of_infinitySum_eq_zero (N := 8) (r := etaExponents)
    (by decide +kernel)).limUnder_eq]
  ring

@[cusp_basis_membership] theorem membership :
    ∃ F : cuspFormsWithCharacter 3 character, (F.val : ℍ → ℂ) = form1 :=
  membershipOfWeightOne etaSeed etaSeed_eq_weightOneFactor

end WeightTwoCusps.Eisenstein.Weight3.Level8.Char3
