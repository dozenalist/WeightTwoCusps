module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! # Discrete logarithms for the local Conrey generators -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

structure LocalLog (modulus : Nat) where
  order : Nat
  logs : Array Nat
  positive : 0 < order
  one : logs[1 % modulus]! = 0
  mul (x y : Nat) : x.Coprime modulus → y.Coprime modulus →
    logs[x * y % modulus]! ≡ logs[x % modulus]! + logs[y % modulus]! [MOD order]

private def tabulate {P : Nat → Nat → Prop} (f : (i : Nat) → Except String {v // P i v}) :
    (n : Nat) → Except String {xs : Array Nat // xs.size = n ∧ ∀ i < n, P i xs[i]!}
  | 0 => pure ⟨#[], rfl, by omega⟩
  | n + 1 => do
    let xs ← tabulate f n
    let v ← f n
    return ⟨xs.val.push v.val, by simp [xs.property.1], by
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · have hx : i < xs.val.size := xs.property.1.symm ▸ h
        rw [getElem!_pos _ i (by simpa [xs.property.1] using hi), Array.getElem_push_lt hx]
        simpa only [getElem!_pos xs.val i hx] using xs.property.2 i h
      · simpa [← xs.property.1, getElem!_pos] using v.property⟩

/-- Multiplication by the mod-four sign identifies the two signs of a power of 5. -/
private def representative (q : ℕ) (signed : Bool) (x : ℕ) : ZMod q :=
  if signed then ((ZMod.χ₄ (x : ZMod 4) : ℤ) : ZMod q) * x else x

private theorem representative_mul (q s x y) :
    representative q s (x*y) = representative q s x * representative q s y := by
  cases s <;> simp only [representative, reduceCtorEq, ite_true, ite_false,
    Nat.cast_mul, map_mul, Int.cast_mul, mul_mul_mul_comm]

private theorem representative_mod (q s x) (hs : s = true → 4 ∣ q) :
    representative q s (x % q) = representative q s x := by
  cases s with
  | false => simp [representative]
  | true =>
    have e : ((x % q : ℕ) : ZMod 4) = (x : ZMod 4) :=
      (ZMod.natCast_eq_natCast_iff ..).2 (by
        change x % q % 4 = x % 4
        exact Nat.mod_mod_of_dvd x (hs rfl))
    simp [representative, e]

/-- Index the generator powers once, then read each unit's logarithm from the index.
The least positive period fixes the modulus of the logarithms. -/
def localLog (q g : Nat) [NeZero q] (hg : g.Coprime q) (signed : Bool)
    (hs : signed = true → 4 ∣ q) : Except String (LocalLog q) := do
  let u := ZMod.unitOfCoprime g hg
  have existsPeriod : ∃ r : ℕ, 0 < r ∧ (g : ZMod q)^r = 1 :=
    ⟨orderOf u, orderOf_pos u, by
      simpa only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_one] using
        congrArg Units.val (pow_orderOf_eq_one u)⟩
  let r := Nat.find existsPeriod
  have hp := Nat.find_spec existsPeriod
  have order : orderOf u = r := le_antisymm
    (orderOf_le_of_pow_eq_one hp.1 (Units.ext (by simpa [u, ZMod.coe_unitOfCoprime] using hp.2)))
    (Nat.find_min' existsPeriod ⟨orderOf_pos u, by
      simpa only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_one] using
        congrArg Units.val (pow_orderOf_eq_one u)⟩)
  let mut powers : Std.DHashMap Nat
      (fun x ↦ {i : ℕ // i < r ∧ (g : ZMod q)^i = (x : ZMod q)}) := {}
  for hi : i in [:r] do
    let x := (g : ZMod q)^i
    powers := powers.insert x.val ⟨i, hi.2.1, (ZMod.natCast_zmod_val x).symm⟩
  let vals ← tabulate (P := fun x i => i < r ∧
      (x.Coprime q → (g : ZMod q)^i = representative q signed x)) (fun x => do
    if hx : x.Coprime q then
      let a := representative q signed x
      let some t := powers.get? a.val | throw s!"missing discrete logarithm modulo {q}"
      return ⟨t.val, t.property.1, fun _ => t.property.2.trans (ZMod.natCast_zmod_val a)⟩
    else return ⟨0, hp.1, fun h => (hx h).elim⟩) q
  have read (x : ℕ) (hx : x.Coprime q) :
      (g : ZMod q)^vals.val[x % q]! = representative q signed x :=
    ((vals.property.2 _ (Nat.mod_lt x (NeZero.pos q))).2 (by simpa using hx)).trans
      (representative_mod q signed x hs)
  have congrPow {i j : ℕ} (e : (g : ZMod q)^i = (g : ZMod q)^j) :
      i ≡ j [MOD r] := by
    rw [← order]
    apply (pow_eq_pow_iff_modEq (x := u)).mp
    exact Units.ext (by simpa [u, ZMod.coe_unitOfCoprime] using e)
  return ⟨r, vals.val, hp.1, by
    have e := read 1 (by simp)
    have c := congrPow (i := vals.val[1 % q]!) (j := 0) (by simpa [representative] using e)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (vals.property.2 _ (Nat.mod_lt _ (NeZero.pos q))).1] using c,
    fun x y hx hy => congrPow (by rw [pow_add, read x hx, read y hy, read _ (hx.mul_left hy),
      representative_mul])⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
