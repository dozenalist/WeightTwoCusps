module

public import Mathlib.Data.Nat.Find
public import Init.Data.Range.Lemmas
public import Init.Data.Array.Lemmas

/-! # Kernel evaluation rules for closed search certificates -/

public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Iterate over a range by structural recursion on its elements. Both traversals
use the same order and stop at the first `ForInStep.done`. -/
theorem forInRange_eq_list {m : Type u → Type v} [Monad m] {β : Type u}
    (r : Std.Legacy.Range) (init : β)
    (f : (a : Nat) → a ∈ r → β → m (ForInStep β)) :
    r.forIn' init f = forIn' (List.range' r.start r.size r.step) init
      (fun a h => f a (Std.Legacy.Range.mem_of_mem_range' h)) :=
  Std.Legacy.Range.forIn'_eq_forIn'_range' r init f

/-- Expose the list recursion when a closed character table maps an array. -/
theorem reflectiveMap {α : Type u} {β : Type v} (f : α → β) (xs : Array α) :
    xs.map f = (xs.toList.map f).toArray := by
  cases xs
  exact List.map_toArray

/-- A kernel-reducible array of residue indices. -/
theorem reflectiveRange (n : ℕ) : Array.range n = (List.range n).toArray :=
  List.toArray_range.symm

theorem exists_succ_of_not_zero {P : ℕ → Prop} (h : ∃ n, P n) (zero : ¬P 0) :
    ∃ n, P (n+1) := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact (zero hn).elim
  | succ n => exact ⟨n, hn⟩

/-- Evaluate least-witness searches one decidable test at a time. This equation
lets the proof evaluator follow the search without reducing well-foundedness proofs. -/
theorem find_eq_leastLoop {P : ℕ → Prop} [DecidablePred P] (h : ∃ n, P n) :
    Nat.find h = if h0 : P 0 then 0 else Nat.find (exists_succ_of_not_zero h h0) + 1 := by
  split
  · exact (Nat.find_eq_zero h).mpr ‹_›
  · exact Nat.find_comp_succ _ _ ‹_›

/-- Read a finite prefix of a least-witness search by structural recursion.
Proof evaluation can share the same predicate at every index. -/
@[expose] def findFrom {P : ℕ → Prop} [DecidablePred P] (h : ∃ n, P n)
    (lo : ℕ) : ℕ → ℕ
  | 0 => Nat.find h
  | n+1 => if P lo then lo else findFrom h (lo+1) n

theorem findFrom_eq {P : ℕ → Prop} [DecidablePred P] (h : ∃ n, P n)
    (lo fuel : ℕ) (prior : ∀ i < lo, ¬P i) : findFrom h lo fuel = Nat.find h := by
  induction fuel generalizing lo with
  | zero => rfl
  | succ fuel ih =>
    rw [findFrom]
    split
    · exact ((Nat.find_eq_iff h).mpr ⟨‹_›, prior⟩).symm
    · apply ih
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact prior i hi
      · assumption

end WeightTwoCusps.Eisenstein.CuspBasis.Search
