module

public import Eisenstein.CuspBasis.Search.EchelonSpan
import all Eisenstein.CuspBasis.Search.LinearAlgebra

/-! Induction over the insertions of the executable augmented coordinate matrix. -/

public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Lift a total insertion invariant through the coordinate solver's actual loop.
The list indexes the columns remaining to be processed. -/
theorem coordinateRows_induction {f : ValueField} {h : ℕ} (cols : Array Column)
    (I : List (Fin cols.size) → Echelon → Prop)
    (base : I (List.finRange cols.size) #[])
    (step : ∀ i is rs, I (i :: is) rs → ∃ out,
      insertColumn f h rs (augmentedColumn cols i) = .ok out ∧ I is out) :
    ∃ out, coordinateRows f h cols = .ok out ∧ I [] out := by
  let R := {rs : Echelon // ∀ r ∈ rs,
    Generated f h (fun v => ∃ i, v = augmentedColumn cols i) r.row}
  let next (i : Fin cols.size) (rs : R) : Except String (ForInStep R) :=
    match eq : insertColumn f h rs.val (augmentedColumn cols i) with
    | .error e => throw e
    | .ok out => pure (.yield ⟨out, fun r hr => .insert (.input ⟨i,rfl⟩) rs.property eq r hr⟩)
  have loop (is : List (Fin cols.size)) (rs : R) (inv : I is rs.val) :
      ∃ t : R, forIn is rs next = .ok t ∧ I [] t.val := by
    induction is generalizing rs with
    | nil => exact ⟨rs, rfl, inv⟩
    | cons i is ih =>
      obtain ⟨out, eq, good⟩ := step i is rs.val inv
      let t : R := ⟨out, fun r hr => .insert (.input ⟨i,rfl⟩) rs.property eq r hr⟩
      have pick : next i rs = .ok (.yield t) := by
        dsimp only [next]
        split <;> rename_i he
        · cases he.symm.trans eq
        · cases he.symm.trans eq
          rfl
      obtain ⟨result, run, endInv⟩ := ih t good
      exact ⟨result, by rw [List.forIn_cons, pick]; exact run, endInv⟩
  obtain ⟨out, run, good⟩ := loop (List.finRange cols.size) ⟨#[], by simp⟩ base
  have augmented : augmentedRows f h cols = .ok out := by
    change (forIn (List.finRange cols.size) _ next >>= fun rs => pure rs) = _
    rw [run]
    rfl
  exact ⟨out.val, by simp [coordinateRows, augmented, Functor.map, Except.map], good⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
