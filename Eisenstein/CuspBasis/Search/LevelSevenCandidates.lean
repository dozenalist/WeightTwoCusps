module

public import Eisenstein.CuspBasis.Search.LevelSevenColumns
public import Eisenstein.CuspBasis.Search.LevelSevenPrimitive
import all Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.CheckedReduction
import all Mathlib.Data.List.Sort

/-! The ordered candidates at the cubic level-seven search's first field tier. -/

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour

private theorem sortDivisors (xs : List ℕ) :
    xs.mergeSort (fun x y => decide (x ≤ y)) = xs.insertionSort (· ≤ ·) :=
  List.mergeSort_eq_insertionSort _ xs

private theorem arrayForIn {α β : Type} {m : Type → Type} [Monad m]
    (xs : Array α) (b : β) (f : (a : α) → a ∈ xs → β → m (ForInStep β)) :
    Array.forIn' xs b f = forIn' xs.toList b (fun a h s => f a (by simpa using h) s) := by
  rw [Array.forIn'_toList]
  rfl

private theorem arrayFilter {α : Type} (p : α → Bool) (xs : Array α) :
    xs.filter p = (xs.toList.filter p).toArray := by cases xs; exact List.filter_toArray

-- Keep transports between equal signature keys in the proof fields of a shape.
private def retag {n m ts} {a b : Key} (h : a = b) (s : Shape n m ts a) : Shape n m ts b :=
  ⟨s.alpha, s.beta, s.dilation, s.order, s.alpha_ok, s.beta_ok, s.positive, s.level,
    h ▸ s.phase, h ▸ s.sign⟩

private def sameKey (a b : Key) : Bool := a.2 == b.2 && a.1.toList == b.1.toList

private theorem sameKey_eq {a b : Key} : sameKey a b = true ↔ a=b := by
  cases a; cases b
  simp only [sameKey, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
  simp [and_comm]

private theorem readShapes_insert {n m ts} (s : Shapes n m ts) (a b : Key)
    (xs : Array (Shape n m ts a)) (fallback : Array (Shape n m ts b)) :
    (s.insert a xs).getD b fallback =
      if h : sameKey a b then xs.map (retag (sameKey_eq.mp h)) else s.getD b fallback := by
  by_cases h : a = b
  · subst b
    have id_eq : (retag (n := n) (m := m) (ts := ts) (a := a) rfl) = id := by
      funext x
      rfl
    simp [sameKey_eq, id_eq]
  · simp [Std.DHashMap.getD_insert, sameKey_eq, h]

attribute [local cbv_eval] reflectiveMap reflectiveRange forInRange_eq_list sortDivisors
  arrayForIn arrayFilter readShapes_insert
attribute [-cbv_eval] Std.DHashMap.getD_insert
attribute [local cbv_opaque] Std.DHashMap.insert

set_option maxHeartbeats 3000000 in
-- Compute the full ordered candidate array from the six character tables.
set_option maxRecDepth 16384 in
public theorem candidates_eq :
    (candidates 7 4 2 6 6 29 (by decide) levelSevenTables sevenPrimitiveCatalogue
      levelSevenTables[1]! #[(6, 0)]).map Subtype.val = terms := by
  cbv

end WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour
