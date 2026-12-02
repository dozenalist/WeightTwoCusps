module

public import Dimension.Character.FrickeEllipticFibers
public import Dimension.Character.FrickePoleDegree

/-! # Simple zeros in the elliptic fibres of the j-map -/

@[expose] public noncomputable section

open AlgebraicCurve ModularCurve.LevelN CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound

namespace WeightTwoCusps.CharacterDimension

section Divisors

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]

/-- The reduced divisor supported on the simple zeros of a function. -/
def simpleZeroDivisor {f : F} (hf : f ≠ 0) : Divisor ℂ F :=
  (ordDivisor f hf).mapRange (fun o : ℤ ↦ if o = 1 then 1 else 0) (by simp)

theorem simpleZeroDivisor_apply {f : F} (hf : f ≠ 0) (v : Place ℂ F) :
    simpleZeroDivisor hf v = if v.ord f = 1 then 1 else 0 := by
  simp [simpleZeroDivisor, ordDivisor_apply]

/-- Shifting by a nonzero constant preserves the poles and separates the zero fibres. -/
theorem ord_shift_by_constant {f : F} (hf : f ≠ 0) (v : Place ℂ F) {c : ℂ} (hc : c ≠ 0)
    (hfc : f - algebraMap ℂ F c ≠ 0) :
    min (v.ord f) 0 = min (v.ord (f - algebraMap ℂ F c)) 0 ∧
      min (v.ord f) (v.ord (f - algebraMap ℂ F c)) ≤ 0 := by
  let d := algebraMap ℂ F c
  have hd : d ≠ 0 := (map_ne_zero _).mpr hc
  have hod : v.ord d = 0 := Place.ord_algebraMap v c
  have hfd : f - d ≠ 0 := hfc
  have h1 := v.min_ord_le_ord_add hf (neg_ne_zero.mpr hd) (show f + -d ≠ 0 by rwa [← sub_eq_add_neg])
  have h2 := v.min_ord_le_ord_add hfd hd (show f - d + d ≠ 0 by rwa [sub_add_cancel])
  have h3 := v.min_ord_le_ord_add hf (neg_ne_zero.mpr hfd) (show f + -(f - d) ≠ 0 by
    rwa [show f + -(f - d) = d by ring])
  rw [Place.ord_neg, hod, ← sub_eq_add_neg] at h1
  rw [sub_add_cancel, hod] at h2
  rw [Place.ord_neg, show f + -(f - d) = d by ring, hod] at h3
  exact ⟨by change min (v.ord f) 0 = min (v.ord (f-d)) 0; omega, h3⟩

theorem simpleZeroDivisor_degree_of_prime_orders {f : F} (hf : f ≠ 0) (p : ℕ)
    (h : ∀ v : Place ℂ F, 0 < v.ord f → v.ord f = 1 ∨ v.ord f = (p : ℤ)) :
    ((p : ℤ)-1) * (simpleZeroDivisor hf).degree =
      (p : ℤ) * Nat.card {v : Place ℂ F // 0 < v.ord f} - (jPolarDivisor hf).degree := by
  classical
  let hz := inv_ne_zero hf
  have hD : ((p : ℤ)-1) • simpleZeroDivisor hf =
      (p : ℤ) • reducedPoleDivisor hz - (ordDivisor f hf + jPolarDivisor hf) := by
    ext v
    simp only [Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, smul_eq_mul,
      simpleZeroDivisor_apply, reducedPoleDivisor, jPolarDivisor, Finsupp.mapRange_apply,
      ordDivisor_apply, Place.ord_inv, neg_lt_zero]
    by_cases hv : 0 < v.ord f
    · obtain ho | ho := h v hv
      · simp [ho]
      · have hp0 : 0 < p := by omega
        rw [ho]
        by_cases hp : (p : ℤ) = 1 <;> simp [hp, hp0]
    · have hne : v.ord f ≠ 1 := by omega
      simp [hv, hne, max_eq_right (by omega : 0 ≤ -(v.ord f))]
  have hg := congrArg Divisor.degree hD
  rw [map_zsmul, map_sub, map_zsmul, map_add, ordDivisor_degree, zero_add, smul_eq_mul,
    smul_eq_mul, reducedPoleDivisor_degree] at hg
  simpa only [Place.ord_inv, neg_lt_zero] using hg

end Divisors

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]

local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E
attribute [local instance] gamma0FrickeField_finiteDimensional gamma0FrickeJ_finiteDimensional

theorem gamma0FrickeJ_sub_ne_zero (c : ℂ) : J - algebraMap ℂ L c ≠ 0 :=
  sub_ne_zero.mpr (fun h ↦ gamma0FrickeJ_transcendental N E (h ▸ isAlgebraic_algebraMap c))

theorem gamma0Fricke_order_dvd_of_branch (c : ℂ) (p : ℕ) (W : Place ℂ E)
    (hp : 0 < p) (hW : W.ord (jK N E - algebraMap ℂ E c) = (p : ℤ))
    (v : Place ℂ L) (hv : 0 < v.ord (J - algebraMap ℂ L c)) :
    v.ord (J - algebraMap ℂ L c) ∣ (p : ℤ) := by
  let x := J - algebraMap ℂ L c
  have hx : algebraMap L E x = jK N E - algebraMap ℂ E c := by
    dsimp only [x]; rw [map_sub, ← IsScalarTower.algebraMap_apply]; rfl
  obtain ⟨V,hV⟩ := Place.exists_restrict_eq (M := E) v
  have hr := V.ord_restrict (F := L) x
  rw [hx,hV] at hr
  have hp' : 0 < W.ord (jK N E - algebraMap ℂ E c) := hW ▸ (by exact_mod_cast hp)
  have hV' : 0 < V.ord (jK N E - algebraMap ℂ E c) :=
    hr ▸ mul_pos (by exact_mod_cast V.ramificationIndex_pos (F := L)) hv
  obtain ⟨g,hg⟩ := exists_fricke_deck_of_common_zero N E (fixedField_eq N E) c W V hp' hV'
  have hf : SemilinearAut.ofAlgAut (σHom N E g) • (jK N E - algebraMap ℂ E c) =
      jK N E - algebraMap ℂ E c := by change σHom N E g _ = _; rw [map_sub, σHom_jK, AlgEquiv.commutes]
  have ho : V.ord (jK N E - algebraMap ℂ E c) = p := by
    rw [← hg, ← hf, SemilinearAut.ord_smul, hW]
  refine ⟨V.ramificationIndex L, ?_⟩
  rw [← ho, hr, mul_comm]

private theorem one_or_prime_of_pos_dvd {o : ℤ} {p : ℕ} (hp : Nat.Prime p) (ho : 0 < o)
    (hd : o ∣ (p : ℤ)) : o = 1 ∨ o = (p : ℤ) := by
  lift o to ℕ using ho.le
  exact_mod_cast hp.eq_one_or_self_of_dvd _ (by exact_mod_cast hd)

theorem gamma0FrickeJ_elliptic_orders (hN : 2 ≤ N) (v : Place ℂ L) :
    (0 < v.ord J → v.ord J = 1 ∨ v.ord J = 3) ∧
    (0 < v.ord (J - algebraMap ℂ L 1728) →
      v.ord (J - algebraMap ℂ L 1728) = 1 ∨ v.ord (J - algebraMap ℂ L 1728) = 2) := by
  constructor
  · intro hv
    apply one_or_prime_of_pos_dvd Nat.prime_three hv
    simpa only [map_zero, sub_zero] using
      gamma0Fricke_order_dvd_of_branch N E 0 3 (analyticPlace N E rho) (by decide)
        (by simpa using (fricke_rho_inertia N E hN).1) v (by simpa using hv)
  · intro hv
    exact one_or_prime_of_pos_dvd Nat.prime_two hv (gamma0Fricke_order_dvd_of_branch N E 1728 2
      (analyticPlace N E I) (by decide) (fricke_I_inertia N E hN).1 v hv)

/-- The simple zeros in each elliptic fibre are exactly as numerous as the arithmetic elliptic points. -/
theorem gamma0FrickeJ_simpleZeroDegrees (hN : 2 ≤ N) :
    (simpleZeroDivisor (gamma0FrickeJ_transcendental N E).ne_zero).degree = gamma0EllipticThreeCount N ∧
    (simpleZeroDivisor (gamma0FrickeJ_sub_ne_zero N E 1728)).degree = gamma0EllipticTwoCount N := by
  let hJ := (gamma0FrickeJ_transcendental N E).ne_zero
  let hS := gamma0FrickeJ_sub_ne_zero N E 1728
  have hpol : jPolarDivisor hS = jPolarDivisor hJ := by
    ext v
    simp only [jPolarDivisor, Finsupp.mapRange_apply, ordDivisor_apply]
    have hs := (ord_shift_by_constant hJ v (by norm_num : (1728 : ℂ) ≠ 0) hS).1
    omega
  have hdeg := jPolarDivisor_degree (gamma0FrickeJ_transcendental N E)
  rw [fricke_j_finrank_eq_index] at hdeg
  have h₂ := simpleZeroDivisor_degree_of_prime_orders hS 2 (fun v ↦ (gamma0FrickeJ_elliptic_orders N E hN v).2)
  have h₃ := simpleZeroDivisor_degree_of_prime_orders hJ 3 (fun v ↦ (gamma0FrickeJ_elliptic_orders N E hN v).1)
  have hi := congrArg (Nat.cast : ℕ → ℤ) (two_mul_gamma0Fricke_I_fiberCard N E hN)
  have hr := congrArg (Nat.cast : ℕ → ℤ) (three_mul_gamma0Fricke_rho_fiberCard N E hN)
  rw [hpol, hdeg] at h₂
  rw [hdeg] at h₃
  push_cast at h₂ h₃ hi hr
  constructor <;> omega

end WeightTwoCusps.CharacterDimension

