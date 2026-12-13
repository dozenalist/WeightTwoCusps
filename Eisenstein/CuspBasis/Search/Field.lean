module

public import Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.CuspBasis.Search.LinearAlgebra

/-! # The complex embedding used by native column arithmetic -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private theorem eval_neg_reverse (z : ℂ) (xs : List ℤ) :
    Poly.evalAt z (xs.reverse.map (fun c : ℤ ↦ -(c : ℚ))) =
      -(TauCeti.Polynomial.ofCoeffList xs).eval₂ (Int.castRingHom ℂ) z := by
  induction xs using List.reverseRecOn with
  | nil => simp [Poly.evalAt]
  | append_singleton xs a ih =>
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      Poly.AtRoot.val_cons, Rat.cast_neg, Rat.cast_intCast, ih,
      TauCeti.Polynomial.ofCoeffList_concat, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Int.coe_castRingHom]
    ring

/-- The monic relation actually used by `ValueField.ofOrder` holds at the positive root. -/
theorem ValueField.root_relation (m : ℕ) [NeZero m] :
    ZMod.stdAddChar (1 : ZMod m) ^ (ValueField.ofOrder m).lower.length =
      cyclotomicValue m (ValueField.ofOrder m).lower := by
  let z := ZMod.stdAddChar (1 : ZMod m)
  let xs := (TauCeti.cyclotomicCoeffs m).tail
  change z ^ (xs.reverse.map (fun c : ℤ ↦ -(c : ℚ))).length =
    Poly.evalAt z (xs.reverse.map (fun c : ℤ ↦ -(c : ℚ)))
  rw [List.length_map, List.length_reverse, eval_neg_reverse]
  apply eq_neg_of_add_eq_zero_left
  have h := congrArg (Polynomial.eval₂ (Int.castRingHom ℂ) z)
    (TauCeti.X_pow_add_ofCoeffList_tail_cyclotomicCoeffs m)
  have hz := (stdAddChar_primitive m).isRoot_cyclotomic (NeZero.pos m)
  have hzero : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom ℂ) z = 0 := by
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hz
  rwa [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, hzero] at h

variable {m : ℕ} [NeZero m]
local notation "val" => cyclotomicValue m

theorem eval_addVal (a b : Poly) : val (addVal a b) = val a + val b := by
  rw [addVal, Poly.val_trim, Poly.val_add]

/-- The scalar and polynomial branches of the native multiplier have the same embedding. -/
theorem ValueField.eval_mul (x y : Poly) :
    val ((ofOrder m).mul x y) = val x * val y := by
  unfold ValueField.mul
  split <;> simp_all [Poly.val_scale, Poly.val_trim, Poly.val_reduce _ (root_relation m),
    Poly.val_mul, mul_comm]

private theorem rootPowers_spec (n : ℕ) :
    let f := ValueField.ofOrder m
    let r := f.rootPowers n
    r.1.size = n ∧ (∀ i < n, val r.1[i]! = ZMod.stdAddChar (1 : ZMod m) ^ i) ∧
      val r.2 = ZMod.stdAddChar (1 : ZMod m) ^ n := by
  induction n with
  | zero => simp [ValueField.rootPowers]
  | succ n ih =>
    obtain ⟨hs, hi, he⟩ := ih
    have step (f : ValueField) : f.rootPowers (n + 1) =
        ((f.rootPowers n).1.push (f.rootPowers n).2,
          Poly.trim (Poly.reduce f.lower (0 :: (f.rootPowers n).2))) := by
      rw [ValueField.rootPowers, Nat.fold_succ]
      rfl
    simp only [step]
    refine ⟨by simpa using congrArg Nat.succ hs, ?_, ?_⟩
    · intro i h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
      · have hin : i < ((ValueField.ofOrder m).rootPowers n).1.size := hs.symm ▸ h
        rw [getElem!_pos _ _ (by simpa [hs] using Nat.lt_succ_of_lt h), Array.getElem_push_lt hin]
        simpa [getElem!_pos, hin] using hi i h
      · simpa [getElem!_pos, Array.getElem_push, hs] using he
    · rw [Poly.val_trim, Poly.val_reduce _ (ValueField.root_relation m), Poly.val_cons, he]
      simp [pow_succ, mul_comm]

theorem ValueField.eval_root (i : ℕ) (hi : i < m) :
    val (ValueField.ofOrder m).roots[i]! = ZMod.stdAddChar (1 : ZMod m) ^ i :=
  (rootPowers_spec (m := m) m).2.1 i hi

end WeightTwoCusps.Eisenstein.CuspBasis.Search
