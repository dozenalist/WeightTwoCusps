module

public import Dimension.Character.CuspStabilizer
public import Dimension.Character.SingularCusps
import Mathlib.Tactic

/-! # The singular-cusp criterion in the analytic cusp coordinate -/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
private theorem fixesCuspLift_iff_translation (g : SL(2, ℤ)) (δ : Gamma0 N) :
    fixesCuspLift g δ ↔ ∃ (j : ℤ) (v : Gamma0 N),
      (v : SL(2, ℤ)) = g⁻¹ * ModularGroup.T ^ j * g ∧ (Gamma0Map N).toHomUnits v = (Gamma0Map N).toHomUnits δ := by
  rw [fixesCuspLift, Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp t.property
    change t.val • ((g * (δ : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma1 N) = _ at ht
    rw [← hj, MulAction.Quotient.smul_coe, smul_eq_mul] at ht
    have h := QuotientGroup.eq.mp ht.symm
    rw [← mul_assoc, ← mul_assoc] at h
    let b := g⁻¹ * ModularGroup.T ^ j * g
    have hb : b ∈ Gamma0 N := by
      have := (Gamma0 N).mul_mem (Gamma1_in_Gamma0 N h) δ.property
      simpa only [mul_assoc, inv_mul_cancel, mul_one, b] using this
    let v : Gamma0 N := ⟨b, hb⟩
    have hv : (Gamma0Map N).toHomUnits (v * δ⁻¹) = 1 :=
      (mem_Gamma1_iff_toHomUnits_eq_one _).mp h
    exact ⟨j, v, rfl, mul_inv_eq_one.mp (by simpa only [map_mul, map_inv] using hv)⟩
  · rintro ⟨j, v, hv, he⟩
    refine ⟨⟨ModularGroup.T ^ j, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) j⟩, ?_⟩
    change ModularGroup.T ^ j • ((g * (δ : SL(2, ℤ))⁻¹ : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma1 N) = _
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, ← mul_assoc, ← mul_assoc, ← hv]
    exact (mem_Gamma1_iff_toHomUnits_eq_one (v * δ⁻¹)).mpr (by rw [map_mul, map_inv, he, mul_inv_cancel])

/-- Triviality of the character on the stabilizer of the lift is equivalent to
triviality on all the integral parabolic translations fixing the analytic cusp. -/
theorem singularAt_iff_parabolic (χ : DirichletCharacter ℂ N) (γ : SL(2, ℤ)) :
    singularAt χ γ⁻¹ ↔ ∀ (j : ℤ) (h : γ * ModularGroup.T ^ j * γ⁻¹ ∈ Gamma0 N),
      χ (Gamma0Map N ⟨_, h⟩) = 1 := by
  constructor
  · intro hs j h
    apply hs
    exact (fixesCuspLift_iff_translation _ _).mpr ⟨j, ⟨_, h⟩, by rw [inv_inv], rfl⟩
  · intro hs δ hδ
    obtain ⟨j, v, hv, he⟩ := (fixesCuspLift_iff_translation _ _).mp hδ
    rw [inv_inv] at hv
    have hh : γ * ModularGroup.T ^ j * γ⁻¹ ∈ Gamma0 N := hv ▸ v.property
    have hv' : v = ⟨_, hh⟩ := Subtype.ext hv
    have he' := congrArg (fun u : (ZMod N)ˣ ↦ χ u) he
    exact he'.symm.trans (hv' ▸ hs j hh)

/-- A single transformation at the primitive width detects a singular cusp. -/
theorem singularAt_iff_primitiveTranslation (χ : DirichletCharacter ℂ N) (γ : SL(2, ℤ)) :
    let w := N / Nat.gcd N ((γ 1 0).natAbs ^ 2)
    let hw := (TauCeti.conj_T_zpow_mem_Gamma0_iff_width_dvd N γ (w : ℤ)).mpr (dvd_refl _)
    singularAt χ γ⁻¹ ↔ χ (Gamma0Map N ⟨_, hw⟩) = 1 := by
  dsimp only
  let w := N / Nat.gcd N ((γ 1 0).natAbs ^ 2)
  let hw := (TauCeti.conj_T_zpow_mem_Gamma0_iff_width_dvd N γ (w : ℤ)).mpr (dvd_refl _)
  let p : Gamma0 N := ⟨_, hw⟩
  let ρ := χ.toUnitHom.comp (Gamma0Map N).toHomUnits
  rw [singularAt_iff_parabolic]
  refine ⟨fun h ↦ h w hw, fun h j hj ↦ ?_⟩
  have hp : ρ p = 1 := Units.ext h
  obtain ⟨n, hn⟩ := (TauCeti.conj_T_zpow_mem_Gamma0_iff_width_dvd N γ j).mp hj
  have he : (⟨_, hj⟩ : Gamma0 N) = p ^ n := by
    apply Subtype.ext
    change γ * ModularGroup.T ^ j * γ⁻¹ = (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹) ^ n
    rw [hn, zpow_mul, conj_zpow]
  have hh : ρ ⟨_, hj⟩ = 1 := by rw [he, map_zpow, hp, one_zpow]
  exact congrArg Units.val hh

end WeightTwoCusps.CharacterDimension
