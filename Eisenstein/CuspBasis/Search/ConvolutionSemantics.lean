module

public import Eisenstein.CuspBasis.Search.Convolution
public import Eisenstein.CuspBasis.Search.Field
import all Init.Data.Nat.Fold

/-! # The integer channel product computes the Cauchy coefficient at the chosen root -/

public noncomputable section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private def entry (a : IntegerChannel) (i : Nat) : ℂ :=
  a.numerators[i]! / (a.denominator : ℂ)

private theorem denominators (xs : List ℚ) (d : ℕ) (hd : 0 < d) :
    let e := xs.foldl (fun e q => e.lcm q.den) d
    0 < e ∧ d ∣ e ∧ ∀ q ∈ xs, q.den ∣ e := by
  induction xs generalizing d with
  | nil => simp [hd]
  | cons q xs ih =>
    obtain ⟨hp, he, hs⟩ := ih (d.lcm q.den) (Nat.lcm_pos hd q.den_pos)
    refine ⟨hp, (Nat.dvd_lcm_left ..).trans he, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (Nat.dvd_lcm_right ..).trans he
    · exact hs y hy

private theorem entry_ofArray (xs : Array ℚ) (i : Nat) : entry (.ofArray xs) i = xs[i]! := by
  let d := xs.foldl (fun e q => e.lcm q.den) 1
  have spec := denominators xs.toList 1 Nat.zero_lt_one
  rw [Array.foldl_toList] at spec
  by_cases hi : i < xs.size
  · let q := xs[i]
    have hd : q.den ∣ d := spec.2.2 q (Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    have prod : (↑(d / q.den) : ℂ) * q.den = d := by exact_mod_cast Nat.div_mul_cancel hd
    simp only [entry, IntegerChannel.ofArray, getElem!_pos, Array.size_map, hi, Array.getElem_map,
      Int.cast_mul, Int.cast_natCast]
    change (q.num : ℂ) * ↑(d / q.den) / d = (q : ℂ)
    rw [Rat.cast_def]
    have hq : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast spec.1.ne'
    field_simp
    linear_combination (q.num : ℂ) * prod
  · simp [entry, IntegerChannel.ofArray, hi, show (default : ℚ) = 0 from rfl]

private theorem channelDiagonal_spec (a b : IntegerChannel) (n : Nat) :
    (channelDiagonal a b n : ℂ) = ∑ i ∈ Finset.range (n + 1), entry a i * entry b (n-i) := by
  have num (t : ℕ) : t.fold (fun i _ acc => acc + a.numerators[i]! * b.numerators[n-i]!) 0 =
      ∑ i ∈ Finset.range t, a.numerators[i]! * b.numerators[n-i]! := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.fold_succ, ih, Finset.sum_range_succ]
  rw [channelDiagonal, num, Rat.mkRat_eq_div]
  push_cast
  simp only [Finset.sum_div, entry, div_mul_div_comm]

private def rowValue (z : ℂ) (cs : List IntegerChannel) (i : Nat) : ℂ :=
  cs.foldr (fun c y => entry c i + z * y) 0

private theorem channels_spec (z : ℂ) (w : Nat) (v : Column) (hw : ∀ p ∈ v, p.length ≤ w)
    (i : Nat) : rowValue z (integerChannels w v) i = Poly.evalAt z v[i]! := by
  by_cases hi : i < v.size
  · induction w generalizing v with
    | zero =>
      have h := hw _ (Array.getElem_mem hi)
      rw [getElem!_pos v i hi, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]
      rfl
    | succ w ih =>
      have htail : ∀ p ∈ v.map List.tail, p.length ≤ w := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hp
        have := hw q hq
        simp [List.length_tail]; omega
      change entry (.ofArray _) i + z * rowValue z (integerChannels w _) i = _
      rw [entry_ofArray, ih _ htail (by simpa using hi)]
      simp only [getElem!_pos, Array.size_map, hi, Array.getElem_map]
      cases v[i] <;> simp [List.headD, Poly.evalAt]
  · induction w generalizing v with
    | zero => simp [rowValue, integerChannels, hi, show (default : Poly) = [] from rfl]
    | succ w ih =>
      have htail : ∀ p ∈ v.map List.tail, p.length ≤ w := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := Array.mem_map.mp hp
        have := hw q hq
        simp [List.length_tail]; omega
      change entry (.ofArray _) i + z * rowValue z (integerChannels w _) i = _
      rw [entry_ofArray, ih _ htail (by simpa using hi)]
      simp [hi, show (default : ℚ) = 0 from rfl, show (default : Poly) = [] from rfl]

private theorem prepared_spec (z : ℂ) (v : Column) (i : ℕ) :
    rowValue z (prepareFactor v) i = Poly.evalAt z v[i]! := by
  apply channels_spec
  have bound (xs : List Poly) (k : ℕ) :
      let w := xs.foldl (fun w p => max w p.length) k
      k ≤ w ∧ ∀ p ∈ xs, p.length ≤ w := by
    induction xs generalizing k with
    | nil => simp
    | cons q qs ih =>
      obtain ⟨h, hs⟩ := ih (max k q.length)
      refine ⟨(le_max_left ..).trans h, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact (le_max_right ..).trans h
      · exact hs p hp
  simpa using (bound v.toList 0).2

private theorem integralDiagonal_spec (z : ℂ) (left right : List IntegerChannel) (n : Nat) :
    Poly.evalAt z (integralDiagonal right n left) =
      ∑ i ∈ Finset.range (n + 1), rowValue z left i * rowValue z right (n-i) := by
  have row (a : IntegerChannel) : Poly.evalAt z (right.map (channelDiagonal a · n)) =
      ∑ i ∈ Finset.range (n + 1), entry a i * rowValue z right (n-i) := by
    induction right with
    | nil => simp [rowValue]
    | cons b bs ih =>
      simp only [List.map_cons, Poly.AtRoot.val_cons, channelDiagonal_spec, ih, Finset.mul_sum,
        ← Finset.sum_add_distrib, rowValue, List.foldr_cons]
      apply Finset.sum_congr rfl
      intros; ring
  induction left with
  | nil => simp [integralDiagonal, rowValue]
  | cons a as ih =>
    simp only [integralDiagonal, Poly.AtRoot.val_add, Poly.AtRoot.val_cons, Rat.cast_zero,
      zero_add, ih, row, Finset.mul_sum, ← Finset.sum_add_distrib, rowValue, List.foldr_cons]
    apply Finset.sum_congr rfl
    intros; ring

theorem productDiagonal_spec (m : ℕ) [NeZero m] (left right : Column) (n : ℕ) :
    cyclotomicValue m (productDiagonal (.ofOrder m) (prepareFactor left) (prepareFactor right) n) =
      ∑ i ∈ Finset.range (n + 1), cyclotomicValue m left[i]! * cyclotomicValue m right[n-i]! := by
  rw [productDiagonal, Poly.val_trim, Poly.val_reduce _ (ValueField.root_relation m)]
  exact (integralDiagonal_spec _ _ _ _).trans (Finset.sum_congr rfl fun i _ => by
    rw [prepared_spec, prepared_spec]; rfl)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
