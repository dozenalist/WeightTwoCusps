module

public import Eisenstein.CuspBasis.Search.Fourier
public import Eisenstein.CuspBasis.Search.Field
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.SieveWindow
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Init.Data.Nat.Fold

/-! # Correctness of the native divisor-sum sieve -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {m : ℕ} [NeZero m]
local notation "val" => cyclotomicValue m

private theorem addMultiples_size (d count : ℕ) (term : ℕ → Option Poly) (v : Column) :
    (addMultiples d count term v).size = v.size := by
  induction count with
  | zero => simp [addMultiples, multiplesFrom]
  | succ n ih =>
    rw [addMultiples, multiplesFrom, Nat.fold_succ]
    cases ht : term (n + 1) <;> simpa [addMultiples, multiplesFrom, ht] using ih

private theorem addMultiples_at (d count : ℕ) (hd : 0 < d) (term : ℕ → Option Poly)
    (v : Column) (i : ℕ) (hi : i < v.size) :
    val (addMultiples d count term v)[i]! = val v[i]! +
      if d ∣ i ∧ 0 < i / d ∧ i / d ≤ count then val ((term (i / d)).getD []) else 0 := by
  induction count with
  | zero =>
    have he : ¬ (d ∣ i ∧ 0 < i / d ∧ i / d ≤ 0) := by omega
    simp only [addMultiples, multiplesFrom, Nat.fold_zero, ite_eq_right he, add_zero]
  | succ n ih =>
    let xs := addMultiples d n term v
    have hsize : xs.size = v.size := addMultiples_size ..
    have hix : i < xs.size := by omega
    change val (match term (n + 1) with
      | none => xs | some y => xs.modify (d * (n + 1)) (addVal · y))[i]! = _
    by_cases hit : d * (n + 1) = i
    · have hq : i / d = n + 1 := by rw [← hit, Nat.mul_div_cancel_left _ hd]
      have hdvd : d ∣ i := ⟨_, hit.symm⟩
      have hprev : val xs[i]! = val v[i]! := by simpa [hq] using ih
      cases ht : term (n + 1) with
      | none => simpa [hdvd, hq, ht] using hprev
      | some y =>
        simp only [hdvd, hq, Nat.zero_lt_succ, le_refl, and_self, ite_true, ht, Option.getD_some]
        rw [getElem!_pos _ _ (by simpa using hix), Array.getElem_modify, ite_eq_left hit,
          eval_addVal]
        simpa [getElem!_pos, hix] using congrArg (· + val y) hprev
    · have same : (d ∣ i ∧ 0 < i / d ∧ i / d ≤ n + 1) ↔
          (d ∣ i ∧ 0 < i / d ∧ i / d ≤ n) := by
        constructor
        · rintro ⟨h, hpos, hle⟩
          have hne : i / d ≠ n + 1 := fun e ↦ hit (e ▸ Nat.mul_div_cancel' h)
          exact ⟨h, hpos, by omega⟩
        · omega
      simp only [same]
      cases ht : term (n + 1) with
      | none => exact ih
      | some y =>
        rw [getElem!_pos _ _ (by simpa using hix), Array.getElem_modify, ite_eq_right hit]
        simpa [getElem!_pos, hix, xs, addMultiples_size, hi] using ih

private def sievePrefix (last : ℕ) (terms : ℕ → Option (ℕ → Option Poly))
    (constant : Poly) (bound : ℕ) : Column :=
  bound.fold (fun j _ xs ↦ match terms (j + 1) with
    | none => xs
    | some f => addMultiples (j + 1) (last / (j + 1)) f xs)
    ((Array.replicate (last + 1) []).set! 0 constant)

private theorem sievePrefix_size (last : ℕ) (terms) (c : Poly) (n : ℕ) :
    (sievePrefix last terms c n).size = last + 1 := by
  induction n with
  | zero => simp [sievePrefix]
  | succ n ih =>
    rw [sievePrefix, Nat.fold_succ]
    cases terms (n + 1) <;> simpa [sievePrefix, addMultiples_size] using ih

private theorem sievePrefix_at (last : ℕ) (terms) (c : Poly) (n i : ℕ) (hi : i ≤ last) :
    val (sievePrefix last terms c n)[i]! = (if i = 0 then val c else 0) +
      ∑ j ∈ Finset.range n, if i ≠ 0 ∧ j+1 ∣ i then
        val (((terms (j+1)).bind (· (i / (j+1)))).getD []) else 0 := by
  induction n with
  | zero =>
    have hlt : i < last + 1 := by omega
    by_cases e : i = 0 <;> simp [sievePrefix, getElem!_pos, hlt, e,
      eq_comm]
  | succ n ih =>
    let xs := sievePrefix last terms c n
    have hix : i < xs.size := by rw [sievePrefix_size]; omega
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    change val (match terms (n+1) with
      | none => xs | some f => addMultiples (n+1) (last / (n+1)) f xs)[i]! = _
    cases ht : terms (n+1) with
    | none => simp [xs]
    | some f =>
      rw [addMultiples_at _ _ (by omega) _ _ _ hix]
      congr 1
      have hle : i / (n+1) ≤ last / (n+1) := Nat.div_le_div_right hi
      have he : (n+1 ∣ i ∧ 0 < i / (n+1) ∧ i / (n+1) ≤ last / (n+1)) ↔
          (i ≠ 0 ∧ n+1 ∣ i) := by
        constructor
        · rintro ⟨hd, hp, _⟩
          exact ⟨fun e ↦ by simp [e] at hp, hd⟩
        · rintro ⟨hp, hd⟩
          exact ⟨hd, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) hd) (by omega), hle⟩
      simp only [he, Option.bind_some]

private theorem divisorSieve_at (last : ℕ) (terms : ℕ → Option (ℕ → Option Poly)) (c : Poly)
    (i : ℕ) (hi : i ≤ last) :
    val (divisorSieve last c terms)[i]! = (if i = 0 then val c else 0) +
      ∑ j ∈ Finset.range i, if j+1 ∣ i then
        val (((terms (j+1)).bind (· (i / (j+1)))).getD []) else 0 := by
  rw [show divisorSieve last c terms = sievePrefix last terms c last from rfl,
    sievePrefix_at _ _ _ _ _ hi]
  apply congrArg (fun x : ℂ ↦ (if i = 0 then val c else 0) + x)
  by_cases h : i = 0
  · simp [h]
  · symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono hi)
    · intro j hj
      have hj' : i ≤ j := by simpa using (Finset.mem_sdiff.mp hj).2
      simp [Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) (by omega : i < j+1)]
    · simp [h]

theorem charData_value (c : Character) (n : ℕ) :
    val ((charData m c).value n) = if n.Coprime c.label.1 then
      ZMod.stdAddChar (1 : ZMod m) ^ (m / c.order * c.exponent n) else 0 := by
  change val (charPoly c.label.1 (m / c.order) c.exponents.toList n) = _
  by_cases hn : n.Coprime c.label.1
  · rw [charPoly, ite_eq_left hn, ite_eq_left hn, Poly.val_shift]
    have e : c.exponents.toList.getD (n % c.label.1) 0 = c.exponent n := by
      simp only [Character.exponent, List.getD, Array.getElem?_toList, getElem!_def]
      cases c.exponents[n % c.label.1]? <;> rfl
    rw [e]
    simp
  · rw [charPoly, ite_eq_right hn, ite_eq_right hn, Poly.val_nil]

private theorem baseTerms_value (tables : Tables) (w : ℕ) (a b : Character) (d h : ℕ) :
    val (((baseTerms (.ofOrder m tables) w a b d).bind (· h)).getD []) =
      val (Poly.scale ((d ^ (w-1) : ℕ) : ℚ)
        (Poly.mul ((charData m b).value h) ((charData m a).value d))) := by
  have hm : (ValueField.ofOrder m).order = m := rfl
  simp only [baseTerms, FourierContext.ofOrder, hm, Poly.val_scale,
    Poly.val_mul, charData_value]
  have hmod (x : ℕ) : ZMod.stdAddChar (1 : ZMod m) ^ (x % m) =
      ZMod.stdAddChar (1 : ZMod m) ^ x := by
    nth_rw 1 [show x % m = x % orderOf (ZMod.stdAddChar (1 : ZMod m)) from
      congrArg (x % ·) (stdAddChar_primitive m).eq_orderOf]
    exact pow_mod_orderOf _ _
  have root (x y : ℕ) : val (ValueField.ofOrder m).roots[(x + y) % m]! =
      ZMod.stdAddChar (1 : ZMod m) ^ y * ZMod.stdAddChar (1 : ZMod m) ^ x := by
    rw [ValueField.eval_root _ (Nat.mod_lt _ (NeZero.pos m)), hmod, pow_add, mul_comm]
  by_cases ha : d.Coprime a.label.1 <;> by_cases hb : h.Coprime b.label.1
  all_goals simp only [Nat.Coprime] at ha hb
  all_goals simp [Nat.Coprime, ha, hb, Poly.val_scale, root]

/-- The multiples sieve computes precisely the twisted divisor-sum coefficients, including
the Bernoulli constant at index zero. The equality uses the executable field's embedding. -/
theorem baseCoeffs_spec (tables : Tables) (f : Factor) (last i : ℕ) (hi : i ≤ last) :
    val (baseCoeffs (.ofOrder m tables) f last)[i]! =
      val (factorPoly (charData m tables[f.alpha]!) (charData m tables[f.beta]!) f.weight 1 i) := by
  rw [baseCoeffs, divisorSieve_at _ _ _ _ hi]
  by_cases e : i = 0
  · subst i
    simp only [ite_true, Finset.range_zero, Finset.sum_empty, add_zero, Poly.val_trim]
    exact Poly.val_reduce _ (ValueField.root_relation m) _
  · simp only [e, ite_false, zero_add, factorPoly, one_dvd, ite_true, Nat.div_one, divisorPoly,
      Poly.val_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> first | exact baseTerms_value .. | rfl

end WeightTwoCusps.Eisenstein.CuspBasis.Search
