module

public import Dimension.Character.FrickePlacesInterior
public import Dimension.Character.FrickePlacesJ
public import Dimension.Character.FrickePoleDivisor
import Mathlib.Tactic

/-! # Interior orders and the ordinary part of the character divisor on X₀(N) -/

@[expose] public noncomputable section

open UpperHalfPlane AlgebraicCurve ModularCurve.LevelN TauCeti
open scoped MatrixGroups ModularForm
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
  (jK jAnalytic_smul)
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E
local notation "n" => Fintype.card (ZMod N)ˣ

attribute [local instance] gamma0FrickeField_finiteDimensional

private theorem map_frickeJ_sub (c : ℂ) :
    algebraMap L E (J - algebraMap ℂ L c) = jK N E - algebraMap ℂ E c := by
  rw [map_sub, ← IsScalarTower.algebraMap_apply]
  rfl

/-- Every finite place on X₀(N) has an interior lift τ with residue j(τ). -/
theorem exists_gamma0Fricke_interior_lift (v : Place ℂ L) (hv : 0 ≤ v.ord J) :
    ∃ τ : ℍ, (analyticPlace N E τ).restrict L = v ∧ 0 < v.ord (J - algebraMap ℂ L (jAnalytic τ)) := by
  obtain ⟨W, rfl⟩ := Place.exists_restrict_eq (M := E) v
  have hW : 0 ≤ W.ord (jK N E) := by
    change 0 ≤ W.ord (algebraMap L E J)
    rw [W.ord_restrict]
    exact mul_nonneg (by positivity) hv
  obtain ⟨τ, rfl⟩ := exists_interior_frickePlace_of_ord_j_nonneg N E W hW
  refine ⟨τ, rfl, ?_⟩
  have h := ord_jSub_pos N E τ
  rw [← map_frickeJ_sub, Place.ord_restrict] at h
  exact pos_of_mul_pos_right h (by positivity)

/-- Restricting both orders to X₀(N) cancels their common ramification factor.
The elliptic order here is that for the level-one orbit. -/
theorem frickeCharacterPower_downstairs_interior_order {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (τ : ℍ) :
    let v := (analyticPlace N E τ).restrict L
    (TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' τ) : ℤ) * v.ord (frickeCharacterPower E A) =
      v.ord (J - algebraMap ℂ L (jAnalytic τ)) * (12*n : ℕ) * orderOfVanishingAt A.val τ := by
  dsimp only
  let W := analyticPlace N E τ
  have h := frickeCharacterPower_interior_order N E A hA τ
  dsimp only at h
  rw [fricke_j_interior_order, ← map_frickeJ_sub] at h
  change _ * W.ord (algebraMap L E (frickeCharacterPower E A)) = W.ord _ * _ * _ at h
  rw [W.ord_restrict, W.ord_restrict] at h
  have hr : (W.ramificationIndex (F := L) : ℤ) ≠ 0 := by exact_mod_cast (W.ramificationIndex_pos (F := L)).ne'
  apply mul_left_cancel₀ hr
  linear_combination h

/-- At a finite nonelliptic j-value the reference form contributes an integral
multiple of 12φ(N) to the principal divisor. -/
theorem frickeCharacterPower_dvd_ord_at_ordinary {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (v : Place ℂ L)
    (hzero : v.ord J = 0) (hi : v.ord (J - 1728) = 0) :
    ((12*n : ℕ) : ℤ) ∣ v.ord (frickeCharacterPower E A) := by
  obtain ⟨τ, hτ, hpos⟩ := exists_gamma0Fricke_interior_lift N E v hzero.ge
  let q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ := Quotient.mk'' τ
  have hqI : q ≠ Quotient.mk'' I := by
    intro h
    obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ), γ • I = τ := Quotient.exact' h
    have hc : jAnalytic τ = 1728 := by rw [← hγ, jAnalytic_smul, jAnalytic_I]
    rw [hc, map_ofNat, hi] at hpos
    omega
  have hqρ : q ≠ Quotient.mk'' ρ := by
    intro h
    obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ), γ • ρ = τ := Quotient.exact' h
    have hr : rho = ρ := by
      apply UpperHalfPlane.ext
      rw [coe_rho]
      apply Complex.ext <;> norm_num [UpperHalfPlane.ρ]
    have hc : jAnalytic τ = 0 := by rw [← hγ, jAnalytic_smul, ← hr, jAnalytic_rho]
    rw [hc, map_zero, sub_zero, hzero] at hpos
    omega
  have he := TauCeti.ModularGroup.ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ hqI hqρ
  have h := frickeCharacterPower_downstairs_interior_order N E A hA τ
  dsimp only at h
  rw [hτ, he, Nat.cast_one, one_mul] at h
  exact ⟨v.ord (J - algebraMap ℂ L (jAnalytic τ)) * orderOfVanishingAt A.val τ, by rw [h]; ring⟩

/-- The divisor remainder of the reference form vanishes at every ordinary point of X₀(N). -/
theorem characterRemainder_at_ordinary {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (v : Place ℂ L)
    (hzero : v.ord J = 0) (hi : v.ord (J - 1728) = 0) :
    divisorRemainder (frickeCuspPoleBound E k +
      ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n) v = 0 := by
  simp only [divisorRemainder, Finsupp.mapRange_apply, Finsupp.add_apply,
    frickeCuspPoleBound, cuspPoleBound, ordDivisor_apply, hzero, lt_irrefl, ite_false, zero_add]
  exact Int.emod_eq_zero_of_dvd (frickeCharacterPower_dvd_ord_at_ordinary N E A hA v hzero hi)

end WeightTwoCusps.CharacterDimension

