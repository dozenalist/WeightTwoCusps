module

public import Dimension.Character.FrickeCuspWidths
public import Dimension.Character.CuspRemainder
public import Dimension.Character.FrickePoleDivisor
import Mathlib.Tactic

/-! # The local remainder in terms of the first Fourier exponent -/

@[expose] public noncomputable section
open AlgebraicCurve CongruenceSubgroup ModularCurve.LevelN
open scoped MatrixGroups ModularForm
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces

namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N]

/-- If N·d=m·h, the positive representative of d modulo m equals
m times the fractional part of h/N, with a full m at integral h/N. -/
theorem cuspRemainder_eq_positive_mod {m h : ℕ} {d : ℤ} (hm : 0 < m)
    (he : (N : ℤ)*d = (m : ℤ)*h) :
    (((d-1) % (m : ℤ) + 1 : ℤ) : ℚ) = cuspRemainder m (h : ZMod N) := by
  let q : ℤ := (h : ℤ) / N
  let r : ℤ := (h : ℤ) % N
  let a : ℤ := d - (m : ℤ)*q
  have hn : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hqr : r + (N : ℤ)*q = h := Int.emod_add_mul_ediv _ _
  have hna : (N : ℤ)*a = m*r := by dsimp [a]; linear_combination he - (m : ℤ)*hqr
  have hr : 0 ≤ r := Int.emod_nonneg _ hn.ne'
  have hlt : r < N := Int.emod_lt_of_pos _ hn
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_right (hna ▸ mul_nonneg hm'.le hr) hn
  have ham : a < m := by
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [hna, mul_comm (N : ℤ)]
    exact mul_lt_mul_of_pos_left hlt hm'
  have haeq : (d-1) % (m : ℤ) = (a-1) % (m : ℤ) := by
    rw [show d-1 = (a-1) + (m : ℤ)*q by dsimp [a]; ring, Int.add_mul_emod_self_left]
  rw [haeq, cuspRemainder]
  have hval : (((h : ZMod N).val : ℕ) : ℤ) = r := by simp [r, ZMod.val_natCast]
  by_cases hz : (h : ZMod N) = 0
  · rw [ite_eq_left hz]
    rw [hz, ZMod.val_zero, Nat.cast_zero] at hval
    have ha0 : a = 0 := by rw [← hval, mul_zero, mul_eq_zero] at hna; exact hna.resolve_left hn.ne'
    rw [ha0]
    have hx : (-1 : ℤ) % m = (m : ℤ)-1 := by
      rw [show (-1 : ℤ) = ((m : ℤ)-1) + (m : ℤ)*(-1) by ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    simp [hx]
  · rw [ite_eq_right hz]
    have hr0 : r ≠ 0 := by
      intro h0
      apply hz
      apply ZMod.val_injective N
      rw [ZMod.val_zero]
      exact_mod_cast hval.trans h0
    have ha0 : 0 < a := by
      apply lt_of_le_of_ne ha
      rintro heq
      rw [← heq, mul_zero] at hna
      exact (mul_ne_zero hm'.ne' hr0) hna.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega), sub_add_cancel]
    apply (eq_div_iff (by exact_mod_cast hn.ne' : (N : ℚ) ≠ 0)).mpr
    rw [mul_comm]
    exact_mod_cast (hna.trans (congrArg ((m : ℤ)*·) hval.symm))

variable (N) (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]
local notation "n" => Fintype.card (ZMod N)ˣ

theorem characterRemainder_at_cusp {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (γ : SL(2,ℤ)) :
    let v := gamma0FrickeCuspAt N E γ⁻¹
    let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
    ((R v + 1 : ℤ) : ℚ) = cuspRemainder (12*n)
      (((cuspTranslationWidth N γ * ordB N (⇑A.val ∣[(k : ℤ)] γ) : ℕ) : ZMod N)) := by
  dsimp only
  let v := gamma0FrickeCuspAt N E γ⁻¹
  have hv := gamma0FrickeCuspAt_ord_neg N E γ⁻¹
  have h := gamma0Fricke_cusp_character_order N E A hA γ
  dsimp only at h
  simp only [divisorRemainder, frickeCuspPoleBound, cuspPoleBound, Finsupp.mapRange_apply,
    Finsupp.add_apply, ordDivisor_apply, ite_eq_left hv]
  rw [show -(((k*n : ℕ) : ℤ) * v.ord (gamma0FrickeJ N E)) - 1 + v.ord (frickeCharacterPower E A) =
      (v.ord (frickeCharacterPower E A) - ((k*n : ℕ) : ℤ)*v.ord (gamma0FrickeJ N E))-1 by ring]
  apply cuspRemainder_eq_positive_mod (Nat.mul_pos (by decide : 0 < 12) Fintype.card_pos)
  rw [h]
  simp only [Nat.cast_mul, cuspTranslationWidth]
  ring

end WeightTwoCusps.CharacterDimension
