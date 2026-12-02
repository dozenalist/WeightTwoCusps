module

public import Dimension.Character.FrickePoleDivisor
public import Dimension.Character.FrickeDegree
public import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_RationalFunctionField_ord_X_nonneg_of_ne_placeInfty
public import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_RationalFunctionField_ord_placeInfty_X
public import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_RationalFunctionField_deg_placeInfty
import Mathlib.Tactic

/-! # Degree and number of poles in the cusp condition -/

@[expose] public noncomputable section
open AlgebraicCurve CongruenceSubgroup
open scoped IntermediateField
namespace WeightTwoCusps.CharacterDimension
variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]

def jPolarDivisor {j : F} (hj : j ≠ 0) : Divisor ℂ F :=
  (ordDivisor j hj).mapRange (fun o : ℤ ↦ max 0 (-o)) (by simp)

def reducedPoleDivisor {j : F} (hj : j ≠ 0) : Divisor ℂ F :=
  (ordDivisor j hj).mapRange (fun o : ℤ ↦ if o < 0 then 1 else 0) (by simp)

theorem reducedPoleDivisor_degree {j : F} (hj : j ≠ 0) :
    (reducedPoleDivisor hj).degree = Nat.card {v : Place ℂ F // v.ord j < 0} := by
  classical
  let D := reducedPoleDivisor hj
  have ha (v : Place ℂ F) : D v = if v.ord j < 0 then 1 else 0 := by
    simp [D, reducedPoleDivisor, ordDivisor_apply]
  have hs (v : Place ℂ F) : v ∈ D.support ↔ v.ord j < 0 := by
    rw [Finsupp.mem_support_iff, ha]
    split_ifs <;> simp_all
  have hc := Nat.card_congr (Equiv.subtypeEquivRight hs)
  change D.degree = _
  rw [← hc, Nat.card_eq_fintype_card, Fintype.card_coe, Divisor.degree_eq_sum_support]
  calc
    _ = ∑ _v ∈ D.support, (1 : ℤ) := Finset.sum_congr rfl fun v hv ↦ by
      rw [ha, ite_eq_left ((hs v).mp hv), IsCurveOver.deg_eq_one_of_isAlgClosed]; norm_num
    _ = _ := by simp

theorem cuspPoleBound_eq {j : F} (hj : j ≠ 0) (t : ℕ) :
    cuspPoleBound hj t = t • jPolarDivisor hj - reducedPoleDivisor hj := by
  ext v
  simp only [cuspPoleBound, jPolarDivisor, reducedPoleDivisor, Finsupp.mapRange_apply,
    Finsupp.sub_apply, Finsupp.smul_apply, ordDivisor_apply, nsmul_eq_mul]
  split_ifs with hp
  · rw [max_eq_right (by omega : 0 ≤ -v.ord j), mul_neg]
  · simp [max_eq_left (by omega : -v.ord j ≤ 0)]

/-- The degree of the polar divisor of any separating coordinate equals
the degree of the extension over the rational subfield it generates. -/
theorem jPolarDivisor_degree {j : F} (hj : Transcendental ℂ j)
    [FiniteDimensional ℂ⟮j⟯ F] : (jPolarDivisor hj.ne_zero).degree = Module.finrank ℂ⟮j⟯ F := by
  classical
  let e := RatFunc.algEquivOfTranscendental j hj
  letI : Algebra (RatFunc ℂ) F := ((algebraMap ℂ⟮j⟯ F).comp e.toAlgHom.toRingHom).toAlgebra
  have hs : (algebraMap (RatFunc ℂ) F).comp e.symm.toRingEquiv.toRingHom =
      (RingEquiv.refl F).toRingHom.comp (algebraMap ℂ⟮j⟯ F) := by
    apply RingHom.ext
    intro a
    change algebraMap ℂ⟮j⟯ F (e (e.symm a)) = _
    rw [e.apply_symm_apply]
    rfl
  have : IsScalarTower ℂ (RatFunc ℂ) F := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap ℂ F a = algebraMap ℂ⟮j⟯ F (e (algebraMap ℂ (RatFunc ℂ) a))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  have : FiniteDimensional (RatFunc ℂ) F :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hs
  let T : TranscendenceTower ℂ (RatFunc ℂ) F := {
    x := RatFunc.X
    hx_indep := linearIndependent_pow_of_transcendental RatFunc.transcendental_X
    v := RationalFunctionField.placeInfty ℂ
    hvdeg := RationalFunctionField.deg_placeInfty ℂ
    hxv := RationalFunctionField.ord_placeInfty_X ℂ
    hxreg := fun _ ↦ RationalFunctionField.ord_X_nonneg_of_ne_placeInfty ℂ }
  have hx : T.xF = j := by
    change ((RatFunc.algEquivOfTranscendental j hj RatFunc.X : ℂ⟮j⟯) : F) = j
    rw [RatFunc.algEquivOfTranscendental_X]
  have hD : jPolarDivisor hj.ne_zero = T.poleDivisor := by
    ext v
    simp [jPolarDivisor, ordDivisor_apply, towerPoleDivisor_eq_max_neg_ord, hx]
  rw [hD, T.degree_poleDivisor_eq_finrank, Algebra.finrank_eq_of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hs]

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

theorem frickeCuspPoleBound_degree (k : ℕ) :
    (frickeCuspPoleBound (N := N) E k).degree =
      (k * Fintype.card (ZMod N)ˣ : ℤ) * (Gamma0 N).index -
        Nat.card {v : Place ℂ (gamma0FrickeField N E) // v.ord (gamma0FrickeJ N E) < 0} := by
  have := gamma0FrickeJ_finiteDimensional N E
  simp only [frickeCuspPoleBound, cuspPoleBound_eq, map_sub, map_nsmul, nsmul_eq_mul,
    jPolarDivisor_degree (gamma0FrickeJ_transcendental N E), fricke_j_finrank_eq_index,
    reducedPoleDivisor_degree, Nat.cast_mul]

end WeightTwoCusps.CharacterDimension
