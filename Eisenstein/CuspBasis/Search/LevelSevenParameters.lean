module

public import Eisenstein.CuspBasis.Search.LevelSevenTables
public import Mathlib.NumberTheory.PrimesCongruentOne
import all Eisenstein.CuspBasis.Search
import all Dimension.Character.Arithmetic
import all Init.Data.Array.Basic

/-! Input dimension, Sturm bound, field tiers and split prime of the cubic example. -/

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour

public theorem dimension_eq : dimension 4 levelSevenTables[1]! = .ok 1 := by
  obtain ⟨cs, c, ht, present⟩ := isConrey_seven_two
  cases ht.symm.trans lookupTarget_seven_two
  rw [dimension_eq_finrank present (by decide),
    CharacterDimension.finrank_eq_cuspDim Conrey.Level7.Char2.kernel 4 (by decide)]
  apply congrArg Except.ok
  decide +kernel

public theorem sturm_eq : 4 * ⌊CharacterDimension.indexTerm 7⌋₊ / 12 = 2 := by decide +kernel

public theorem splitPrime_eq :
    Nat.find (Nat.exists_prime_gt_modEq_one (k := 7) 7 (by decide)) = 29 := by
  apply (Nat.find_eq_iff _).mpr
  exact ⟨by decide, fun n h =>
    (by decide : ∀ i : Fin 29, ¬(i.val.Prime ∧ 7 < i.val ∧ i.val ≡ 1 [MOD 7])) ⟨n,h⟩⟩

public theorem fieldOrders_eq (h : 0 < levelSevenTables[1]!.order) :
    fieldOrders levelSevenTables levelSevenTables[1]!.order h =
      (6, [⟨6, by decide, by decide⟩]) := by
  change fieldOrders levelSevenTables 3 (by decide) = _
  have exp : levelSevenTables.foldl (fun m c => m.lcm c.order) 3 = 6 := by decide
  let z := levelSevenTables.foldl (fun m c => m.lcm c.order) 3
  let a := z.gcd (Nat.lcm 2 3)
  have initial : a = 6 := by
    change z.gcd (Nat.lcm 2 3) = 6
    rw [show z = 6 from exp]
    decide
  have empty : (z / a).primeFactorsList = [] := by
    rw [initial, show z = 6 from exp]
    norm_num
  have empty' : (z / a).primeFactorsList.attach = [] := List.length_eq_zero_iff.mp (by simp [empty])
  apply Prod.ext exp
  change List.scanl _ (⟨a, _⟩ : {m : ℕ // 0 < m ∧ 3 ∣ m}) (z / a).primeFactorsList.attach = _
  rw [empty', List.scanl_nil]
  exact congrArg (fun x => [x]) (Subtype.ext initial)

public theorem partition_false {α : Type*} (xs : Array α) :
    xs.partition (fun _ => false) = (#[],xs) := by
  rcases xs with ⟨l⟩
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    simpa [Array.partition, List.foldl_append] using congrArg
      (fun p : Array α × Array α => (p.1, p.2.push a)) ih

end WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour
