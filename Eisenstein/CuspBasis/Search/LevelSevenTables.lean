module

public import Eisenstein.CuspBasis.Search.TargetTable
public import Eisenstein.CuspBasis.Search.Correctness
public import Eisenstein.Characters.«7»
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.Logarithms
import all Eisenstein.CuspBasis.Search.CheckedReduction
import all Mathlib.Data.Nat.Find

/-! The computed Conrey tables modulo seven, shared by every weight and precision. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

def levelSevenTables : Array Character := #[
  ⟨(7, 1), 1, #[0, 0, 0, 0, 0, 0, 0]⟩,
  ⟨(7, 2), 3, #[0, 0, 2, 1, 1, 2, 0]⟩,
  ⟨(7, 3), 6, #[0, 0, 2, 1, 4, 5, 3]⟩,
  ⟨(7, 4), 3, #[0, 0, 1, 2, 2, 1, 0]⟩,
  ⟨(7, 5), 6, #[0, 0, 4, 5, 2, 1, 3]⟩,
  ⟨(7, 6), 2, #[0, 0, 0, 1, 0, 1, 1]⟩]

private theorem find_seven {P : ℕ → Prop} [DecidablePred P] (h : ∃ n, P n) :
    Nat.find h = findFrom h 0 7 := (findFrom_eq h _ _ (by simp)).symm

attribute [local cbv_eval] find_seven forInRange_eq_list reflectiveMap reflectiveRange

set_option maxHeartbeats 3000000 in
-- Unfold the finite logarithm tables for all six labels.
set_option maxRecDepth 16384 in
theorem lookupTarget_seven (j : Fin 6) : lookupTarget 7 (j.val + 1) =
    .ok (Thunk.mk fun _ => levelSevenTables, levelSevenTables[j.val]!) := by
  apply lookupTarget_of_forced
  fin_cases j <;> cbv

theorem lookupTarget_seven_two : lookupTarget 7 2 =
    .ok (Thunk.mk fun _ => levelSevenTables, levelSevenTables[1]!) :=
  lookupTarget_seven 1

theorem isConrey_seven_two : IsConrey 2 Conrey.Level7.Char2.character := by
  apply isConrey_of_targetTable
  rw [targetTable, lookupTarget_seven_two]
  rfl

end WeightTwoCusps.Eisenstein.CuspBasis.Search
