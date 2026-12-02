module

public import Dimension.Character.FrickeCuspRemainder
public import Dimension.Character.CuspFourierMultiplier
import Mathlib.Tactic

/-! # The sum of the geometric cusp corrections -/

@[expose] public noncomputable section
open AlgebraicCurve CongruenceSubgroup ModularGroup ModularCurve.LevelN
open scoped MatrixGroups ModularForm Pointwise
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces
namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N]

theorem cuspRemainder_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (cuspRemainder (N := N) m) := by
  have hn : (0 : ℚ) < N := by exact_mod_cast NeZero.pos N
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have hlt (s : ZMod N) (hs : s ≠ 0) : cuspRemainder m s < m := by
    rw [cuspRemainder, ite_eq_right hs, div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast ZMod.val_lt s) hm'
  intro a b h
  by_cases ha : a = 0
  · subst a
    by_contra hb
    have hlt' := hlt b (Ne.symm hb)
    rw [← h] at hlt'
    simp [cuspRemainder] at hlt'
  by_cases hb : b = 0
  · subst b
    have ht := hlt a ha
    rw [h] at ht
    simp [cuspRemainder] at ht
  rw [cuspRemainder, ite_eq_right ha, cuspRemainder, ite_eq_right hb] at h
  have h' := (div_left_inj' hn.ne').mp h
  exact ZMod.val_injective N (by exact_mod_cast mul_left_cancel₀ hm'.ne' h')

variable (N) (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]
local notation "n" => Fintype.card (ZMod N)ˣ
local instance : Fintype (subgroupCusps (Gamma0 N)) := Fintype.ofFinite _

theorem gamma0FrickeCuspEquiv_mk (g : SL(2,ℤ)) :
    (gamma0FrickeCuspEquiv N E (cycleClass (Gamma0 N) T g)).val = gamma0FrickeCuspAt N E g :=
  gamma0Fricke_placeOrbitEquiv_mk N E (cuspPlace N E) T
    (fricke_fullCusp_inertia_of_bound N E (fricke_cusp_pole_bound N E)).2 _
    (gamma0FrickeCuspAt_ord_neg N E) (gamma0FrickeCuspAt_covers N E) g

/-- Adding one to each cusp remainder accounts for strict vanishing at
integral exponents. Reflection pairs the other fractional exponents. -/
theorem character_sum_cusp_remainders {k : ℕ} {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
    2 * ∑ C : subgroupCusps (Gamma0 N), ((R (gamma0FrickeCuspEquiv N E C).val + 1 : ℤ) : ℚ) =
      (12*n : ℚ) * ((gamma0CuspCount N : ℚ) + cuspTerm K.contains) := by
  classical
  let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
  let expn (g : SL(2,ℤ)) := cuspTranslationWidth N g * ordB N (⇑A.val ∣[(k : ℤ)] g)
  let s (C : subgroupCusps (Gamma0 N)) := expn C.out.out⁻¹
  let e := gamma0FrickeCuspEquiv N E
  have hv (g : SL(2,ℤ)) : ((R (e (cycleClass (Gamma0 N) T g⁻¹)).val + 1 : ℤ) : ℚ) =
      cuspRemainder (12*n) (expn g : ZMod N) := by
    rw [show (e (cycleClass (Gamma0 N) T g⁻¹)).val = _ from gamma0FrickeCuspEquiv_mk N E g⁻¹]
    exact characterRemainder_at_cusp N E A hA g
  have hC (C : subgroupCusps (Gamma0 N)) :
      ((R (e C).val + 1 : ℤ) : ℚ) = cuspRemainder (12*n) (s C : ZMod N) := by
    have h := hv C.out.out⁻¹
    rwa [inv_inv, cycleClass_out] at h
  have he (g : SL(2,ℤ)) : (s (cycleClass (Gamma0 N) T g⁻¹) : ZMod N) = expn g :=
    cuspRemainder_injective (Nat.mul_pos (by decide : 0 < 12) Fintype.card_pos)
      ((hC _).symm.trans (hv g))
  have hs (g : SL(2,ℤ)) : jetRoot N ^ s (cycleClass (Gamma0 N) T g⁻¹) =
      χ (Gamma0Map N (primitiveCuspTranslation N g)) := by
    have hh := congrArg ZMod.val (he g)
    simp only [ZMod.val_natCast] at hh
    have ho : orderOf (jetRoot N) = N := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).eq_orderOf.symm
    have hpow (i : ℕ) : jetRoot N ^ (i % N) = jetRoot N ^ i := by
      simpa only [ho] using pow_mod_orderOf (jetRoot N) i
    rw [← hpow (s _), hh, hpow]
    have hl := primitiveMultiplier_eq_fourierOrder A hA g
    have hg : Good N (⇑A.val ∣[(k : ℤ)] g) := ⟨gamma1_slash_periodic A.val g,
      A.val.holo'.slash _ _, ModularFormClass.bdd_at_infty_slash A.val g⟩
    simpa only [expn, ordB, TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction
      (hg.analyticAt (castN_pos N))] using hl
  have h := sum_cuspRemainder_of_primitiveMultiplier χ K (12*n) s hs
  change 2 * ∑ C, ((R (e C).val + 1 : ℤ) : ℚ) = _
  simp_rw [hC]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, gamma0GeometricCuspCount_eq_cuspCount] using h

/-- The geometric sum, indexed by the actual poles of j on the fixed field. -/
theorem character_sum_cusp_remainders_places {k : ℕ} {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    [Fintype {v : Place ℂ (gamma0FrickeField N E) // v.ord (gamma0FrickeJ N E) < 0}]
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
    2 * (((∑ v : {v : Place ℂ (gamma0FrickeField N E) // v.ord (gamma0FrickeJ N E) < 0}, R v.val : ℤ) : ℚ) +
      gamma0CuspCount N) = (12*n : ℚ) * ((gamma0CuspCount N : ℚ) + cuspTerm K.contains) := by
  classical
  let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
  let e := gamma0FrickeCuspEquiv N E
  have h := character_sum_cusp_remainders N E K A hA
  change 2 * ∑ C, ((R (e C).val + 1 : ℤ) : ℚ) = _ at h
  rw [e.sum_comp (fun v ↦ ((R v.val + 1 : ℤ) : ℚ))] at h
  change 2 * (((∑ v : {v : Place ℂ (gamma0FrickeField N E) // v.ord (gamma0FrickeJ N E) < 0}, R v.val : ℤ) : ℚ) +
    gamma0CuspCount N) = _
  simpa only [Int.cast_sum, Int.cast_add, Int.cast_one, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, gamma0Fricke_poleCount] using h

end WeightTwoCusps.CharacterDimension
