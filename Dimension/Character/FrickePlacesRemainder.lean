module

public import Dimension.Character.FrickePlacesOrdinary
public import Dimension.Character.EllipticOrder
import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus
import Mathlib.Tactic

/-! # Interior coefficients of the character remainder divisor -/

@[expose] public noncomputable section

open AlgebraicCurve UpperHalfPlane ModularCurve.LevelN TauCeti
open scoped MatrixGroups Manifold ModularForm
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure (jK)
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces
open P2MW.S_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus.AlgebraicCurve.RegularDifferentialsFinrank
  (ord_nonneg_of_mem_valuationSubring)

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E
local notation "M" => (12 * Fintype.card (ZMod N)ˣ : ℕ)

attribute [local instance] gamma0FrickeField_finiteDimensional

private theorem fricke_restrict_chart {τ : ℍ} :
    let v := (analyticPlace N E τ).restrict L
    0 ≤ v.ord J ∧ 0 < v.ord (J - algebraMap ℂ L (jAnalytic τ)) := by
  let W := analyticPlace N E τ
  have h := ord_nonneg_of_mem_valuationSubring W (algebraMap_mem_analyticPlace N E τ (jGen N))
  change 0 ≤ W.ord (algebraMap L E J) at h
  have hs : algebraMap L E (J - algebraMap ℂ L (jAnalytic τ)) = jK N E - algebraMap ℂ E (jAnalytic τ) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  have hp := ord_jSub_pos N E τ
  rw [← hs, Place.ord_restrict] at hp
  rw [W.ord_restrict] at h
  exact ⟨nonneg_of_mul_nonneg_right h (by exact_mod_cast W.ramificationIndex_pos (F := L)),
    pos_of_mul_pos_right hp (by positivity)⟩

/-- The parameter s is the ramification index of the analytic chart ℍ → X₀(N).
Its product with the order of the coarse coordinate gives the full elliptic order. -/
theorem exists_gamma0_interior_scale (τ : ℍ) :
    let v := (analyticPlace N E τ).restrict L
    ∃ s : ℕ, 0 < s ∧ s ∣ M ∧
      (s : ℤ) * v.ord (J - algebraMap ℂ L (jAnalytic τ)) =
        TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' τ) ∧
      ∀ {k : ℕ} {χ : DirichletCharacter ℂ N} (A : modFormCharSpace (k : ℤ) χ.toUnitHom), A ≠ 0 →
        (s : ℤ) * v.ord (frickeCharacterPower E A) = (M : ℤ) * orderOfVanishingAt A.val τ := by
  dsimp only
  let W := analyticPlace N E τ
  obtain ⟨e, he, hj, hall⟩ := exists_fricke_character_interior_scale N E τ
  let s := e * W.ramificationIndex (F := L)
  have hs : 0 < s := Nat.mul_pos he (W.ramificationIndex_pos (F := L))
  have hcalc (x : L) : (s : ℤ) * (W.restrict L).ord x = (e : ℤ)*W.ord x.val := by
    change ((e * W.ramificationIndex (F := L) : ℕ) : ℤ) * _ = _ * W.ord (algebraMap L E x)
    rw [Nat.cast_mul, W.ord_restrict, mul_assoc]
  have ho : (s : ℤ) * (W.restrict L).ord (J - algebraMap ℂ L (jAnalytic τ)) =
      TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' τ) := by
    rw [hcalc, ← fricke_j_interior_order]
    exact hj
  have hw := (fricke_restrict_chart (τ := τ) N E).2
  change 0 < (W.restrict L).ord (J - algebraMap ℂ L (jAnalytic τ)) at hw
  have hle : (s : ℤ) ≤ TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' τ) := by
    rw [← ho]
    exact le_mul_of_one_le_right (by positivity) (by omega)
  have hthree := TauCeti.ModularGroup.ellipticOrder_le_three (Quotient.mk'' τ)
  have hd : s ∣ 12 := by
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3) with h | h | h <;> rw [h] <;> decide
  exact ⟨s, hs, dvd_mul_of_dvd_left hd _, ho, fun A hA ↦ (hcalc _).trans (hall A hA)⟩

/-- The discarded interior coefficient is M/s times the least nonnegative
residue of the actual analytic order modulo the chart index s. -/
theorem fricke_interior_remainder {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (τ : ℍ) (s : ℕ)
    (hs : 0 < s) (hd : s ∣ M)
    (hscale : (s : ℤ) * ((analyticPlace N E τ).restrict L).ord (J - algebraMap ℂ L (jAnalytic τ)) =
      TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' τ)) :
    let v := (analyticPlace N E τ).restrict L
    divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) M v =
      ((M : ℤ) / (s : ℤ)) * (orderOfVanishingAt A.val τ % s) := by
  dsimp only
  let v := (analyticPlace N E τ).restrict L
  have hchart := fricke_restrict_chart (τ := τ) N E
  obtain ⟨r, _, _, hr, hAord⟩ := exists_gamma0_interior_scale N E τ
  have hrs : r = s := by
    exact_mod_cast mul_right_cancel₀ hchart.2.ne' (hr.trans hscale.symm)
  subst r
  obtain ⟨d,hm⟩ := hd
  have hM : 0 < M := Nat.mul_pos (by decide) Fintype.card_pos
  have hd' : 0 < d := by
    by_contra! hz
    have : d = 0 := by omega
    exact hM.ne' (hm.trans (by rw [this, Nat.mul_zero]))
  have hM' : (M : ℤ) = (s : ℤ)*d := by exact_mod_cast hm
  have hord := hAord A hA
  rw [hM', mul_assoc] at hord
  have hord' := mul_left_cancel₀ (show (s : ℤ) ≠ 0 by exact_mod_cast hs.ne') hord
  simp only [divisorRemainder, Finsupp.mapRange_apply, Finsupp.add_apply,
    frickeCuspPoleBound, cuspPoleBound, ordDivisor_apply, if_neg (not_lt.mpr hchart.1), zero_add, hord']
  rw [hM', mul_comm (s : ℤ) (d : ℤ), Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hd')]
  simp [hs.ne']

end WeightTwoCusps.CharacterDimension

