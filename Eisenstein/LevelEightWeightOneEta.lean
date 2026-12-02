module

public import Eisenstein.Characters.«8»
public import Eisenstein.Tactic.ProductCoefficient
public import WeightTwoCusps.EtaQuotient.Multiplier.RestrictedMultiplier
public import WeightTwoCusps.EtaQuotient.QExpansion.Euler

/-! The weight-one eta quotient at level eight with character of discriminant −8.
Its zeroth and first Fourier coefficients fix the normalization of the Eisenstein series. -/

@[expose] public noncomputable section

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
open WeightTwoCusps.EtaQuotient

namespace WeightTwoCusps.Eisenstein.Weight3.Level8.Char3

open Conrey.Level8.Char3 (character)

def etaExponents : Fin 8 → ℤ := ![-2, 3, 0, 3, 0, 0, 0, -2]
abbrev etaFun := etaQuotient 8 etaExponents
theorem wt : HasWeight 8 etaExponents 1 := by unfold HasWeight; decide +kernel

private theorem restricted_sign {d : ℤ} (hd : Odd d) :
    (ZMod.χ₈ d : ℂ) * translationCharacter ((6 * (d - 1) : ℤ) : ZMod 24) =
      character (d : ZMod 8) := by
  have h12 : translationCharacter (12 : ZMod 24) = -1 := by
    rw [show (12 : ZMod 24) = 6 + 6 from rfl, AddChar.map_add_eq_mul, translationCharacter_six,
      Complex.I_mul_I]
  let r := d % 8
  have h8 : (d : ZMod 8) = (r : ZMod 8) := (ZMod.intCast_mod d 8).symm
  have h24 : ((6 * (d - 1) : ℤ) : ZMod 24) = ((6 * (r - 1) : ℤ) : ZMod 24) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-2 * (d / 8), by dsimp [r]; norm_num; omega⟩
  rw [h8, h24, Conrey.Level8.Char3.apply_table, stdAddChar_two]
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by obtain ⟨x, hx⟩ := hd; dsimp [r]; omega
  rcases hr with h | h | h | h <;> rw [h] <;>
    norm_num [ZMod.χ₈, h12] <;> first
    | rfl
    | change -translationCharacter 0 = (-1 : ℂ) ^ 1; simp
    | change translationCharacter 12 = (-1 : ℂ) ^ 1; simp [h12]

private theorem restricted_multiplier (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 (24 * 8))
    (hb : (24 : ℤ) ∣ γ 0 1) :
    slashMultiplier 8 etaExponents 1 γ = character (γ 1 1) := by
  let d := γ 1 1
  have hc := Eta.level_dvd_lower_left (24 * 8) γ hγ
  have h24 : (24 : ℤ) ∣ γ 1 0 := dvd_trans (by decide : (24 : ℤ) ∣ (24 * 8 : ℕ)) hc
  have hd : Odd d := odd_lowerRight_of_mem_Gamma0_four γ (mem_Gamma0_divisor (by decide) γ hγ)
  have hmul (m : {m // m ∈ (8 : ℕ).divisors}) :=
    halfMultiplier_divisorConjugate_restricted halfMultiplier_eq_extendedJacobi m.property γ hγ hb
  rw [slashMultiplier_eq_prod_halfMultiplier wt γ (mem_Gamma0_divisor (dvd_mul_left 8 24) γ hγ)]
  simp_rw [hmul]
  rw [Finset.prod_attach (8 : ℕ).divisors
    (fun m ↦ ((extendedJacobi m d : ℂ) * halfMultiplier γ) ^ exponent etaExponents m)]
  have hf : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  have h4 : extendedJacobi 4 d = extendedJacobi 2 d * extendedJacobi 2 d :=
    extendedJacobi.mul_left (a := 2) (b := 2) (by decide) (by decide) d
  have h8 : extendedJacobi 8 d = extendedJacobi 2 d * extendedJacobi 4 d :=
    extendedJacobi.mul_left (a := 2) (b := 4) (by decide) (by decide) d
  have htwo := extendedJacobi.eq_one_or_neg_one (a := 2) (d := d) (by
    rw [← Int.isCoprime_iff_gcd_eq_one, isCoprime_comm, Int.isCoprime_two_right]
    exact hd)
  have hsq : halfMultiplier γ ^ 2 = translationCharacter ((6 * (d - 1) : ℤ) : ZMod 24) := by
    rw [halfMultiplier_restricted_eq halfMultiplier_eq_extendedJacobi γ hb h24, mul_pow,
      ← Int.cast_pow, extendedJacobi_matrix_sq, Int.cast_one, one_mul, ← AddChar.map_nsmul_eq_pow]
    congr 1
    push_cast
    simp only [nsmul_eq_mul]
    ring
  rw [← restricted_sign hd, ← extendedJacobi.at_two hd, ← hsq, hf]
  norm_num [Finset.prod_insert, exponent, etaExponents, h8, h4, -zpow_neg]
  rcases htwo with h | h <;> rw [h] <;> push_cast <;> field_simp [halfMultiplier_ne_zero γ]

theorem eta_slash (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 8) :
    etaFun ∣[(1 : ℤ)] γ = character (γ 1 1) • etaFun := by
  let A := multiplierCharacter wt
  let B := character.toUnitHom.comp (Gamma0Map 8).toHomUnits
  let H := (A / B).ker.map (Gamma0 8).subtype
  have mem {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma0 8) :
      δ ∈ H ↔ slashMultiplier 8 etaExponents 1 δ = character (δ 1 1) := by
    change _ ∈ Subgroup.map _ _ ↔ _
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨⟨_, h⟩, hh, rfl⟩
      change A _ / B _ = 1 at hh
      exact congrArg Units.val (div_eq_one.mp hh)
    · intro h
      exact ⟨⟨δ, hδ⟩, div_eq_one.mpr (Units.ext h), rfl⟩
  have hAll : Gamma0 8 ≤ H := by
    apply Gamma0_le_of_translations_of_restricted 8 24 (by decide) (by decide)
    · rw [mem (by rw [Gamma0_mem]; decide +kernel : ModularGroup.T ∈ Gamma0 8),
        slashMultiplier_T_eq_one (by decide +kernel)]
      exact (map_one character).symm
    · rw [mem (by rw [Gamma0_mem]; decide +kernel : lowerUnipotent 8 ∈ Gamma0 8),
        slashMultiplier_lower_eq_one wt (by decide +kernel)]
      exact (map_one character).symm
    · intro δ hδ hb
      exact (mem (mem_Gamma0_divisor (dvd_mul_left 8 24) δ hδ)).mpr (restricted_multiplier δ hδ hb)
  rw [slash_eq_multiplier_smul wt γ hγ, (mem hγ).mp (hAll hγ)]

def seedMF : ModularForm (Gamma1 8) 1 where
  toFun := etaFun
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    change etaFun ∣[(1 : ℤ)] γ = _
    rw [eta_slash γ (Gamma1_in_Gamma0 _ hγ),
      ((Gamma1_mem 8 γ).mp hγ).2.1, map_one, one_smul]
  holo' := holo 8 etaExponents
  bdd_at_cusps' := by
    intro c hc
    apply bounded_at_cusps_of_holomorphicAtCusps (by decide) wt (by decide +kernel)
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

/-- The normalized eta quotient with coefficients 1/2 and 1 in degrees zero and one. -/
def etaSeed : modFormCharSpace 1 character.toUnitHom := (1/2 : ℂ) •
  (⟨seedMF, (mem_modFormCharSpace_iff_nebentypus _ _ _).mpr
    (fun g ↦ eta_slash g.val g.property)⟩ : modFormCharSpace 1 character.toUnitHom)

theorem etaSeed_zero : (qExpansion 1 etaSeed.val).coeff 0 = 1 / 2 := by
  rw [etaSeed, Submodule.coe_smul, FunLike.coe_smul, ModularForm.qExpansion_smul
    one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map _), map_smul]
  change (1 / 2 : ℂ) * (qExpansion 1 etaFun).coeff 0 = _
  rw [qExpansion_coeff_leading (by decide +kernel), mul_one]

theorem etaSeed_one : (qExpansion 1 etaSeed.val).coeff 1 = 1 := by
  rw [etaSeed, Submodule.coe_smul, FunLike.coe_smul, ModularForm.qExpansion_smul
    one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map _), map_smul]
  change (1 / 2 : ℂ) * (qExpansion 1 etaFun).coeff (0 + 1) = _
  rw [qExpansion_coeff_leading_add_one (v := 0) (by decide +kernel)]
  norm_num [exponent, etaExponents]

end WeightTwoCusps.Eisenstein.Weight3.Level8.Char3
