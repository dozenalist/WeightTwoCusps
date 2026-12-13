module

public import Eisenstein.CuspBasis.Search.PivotRank
public import Eisenstein.CuspBasis.Search.InsertionComplete
public import Eisenstein.CuspBasis.Search.ColumnNormalForm
public import Eisenstein.CuspBasis.Search.AugmentedComplete
public import Eisenstein.CuspBasis.Search.TargetLoop
public import Eisenstein.CuspBasis.Search.RetainedSpanning
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.CuspBasis.Search.Certificate
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.EchelonSpan
import all Eisenstein.CuspBasis.Search.PivotRank
import all Eisenstein.CuspBasis.Search.RetainedSpanning

/-! Completeness of the two echelon computations used for Fourier targets and coordinates. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search
open Module Submodule

abbrev InvertsPivots (m : ℕ) [NeZero m] : Prop :=
  ∀ x, (ValueField.ofOrder m).Reduced x → x ≠ [] → ∃ c,
    (ValueField.ofOrder m).inverse x = .ok c ∧ (ValueField.ofOrder m).Reduced c ∧
      cyclotomicValue m c * cyclotomicValue m x = 1

variable {m h : ℕ} [NeZero m]

private theorem PivotBasis.insert {rs : Echelon} (prev : PivotBasis m h rs)
    (inv : InvertsPivots m) (v : Column) (height : h ≤ v.size)
    (red : (ValueField.ofOrder m).ReducedColumn v) :
    ∃ out, insertColumn (.ofOrder m) h rs v = .ok out ∧ PivotBasis m h out ∧
      pivotSpan m h out.toList = pivotSpan m h rs.toList ⊔ span ℂ {rowPrefix m h v} := by
  classical
  obtain ⟨out, run, piv, canon, space, size⟩ :=
    insertColumn_complete rs prev.pivots prev.canonical v height red inv
  exact ⟨out, run, prev.afterInsert piv canon _ space (fun hi => by simpa [hi] using size)
    (fun ho => by simpa [ho] using size), space⟩

/-- The executable coordinate matrix spans the input equations on its first
`h` entries. The appended identity block is carried through the same insertions. -/
theorem coordinateRows_complete (inv : InvertsPivots m) (cols : Array Column)
    (height : ∀ c ∈ cols, c.size = h)
    (red : ∀ c ∈ cols, (ValueField.ofOrder m).ReducedColumn c) :
    ∃ out, coordinateRows (.ofOrder m) h cols = .ok out ∧ PivotBasis m h out ∧
      ∀ c ∈ cols, rowPrefix m h c ∈ pivotSpan m h out.toList := by
  let v (i : Fin cols.size) := rowPrefix m h cols[i]
  let all := remainingSpan v (List.finRange cols.size)
  let I (is : List (Fin cols.size)) (rs : Echelon) :=
    PivotBasis m h rs ∧ all ≤ pivotSpan m h rs.toList ⊔ remainingSpan v is
  have base : I (List.finRange cols.size) #[] := ⟨PivotBasis.empty, le_sup_right⟩
  have one : (ValueField.ofOrder m).Reduced [1] :=
    ⟨by decide, ValueField.lower_length_pos m⟩
  obtain ⟨out, run, piv, cover⟩ := coordinateRows_induction cols I base (by
    intro i is rs old
    have len := height _ (Array.getElem_mem i.isLt)
    have sz : h ≤ (augmentedColumn cols i).size := by simp [augmentedColumn, len]
    have canonical : (ValueField.ofOrder m).ReducedColumn (augmentedColumn cols i) := by
      intro x hx
      rcases Array.mem_append.mp hx with ha | hb
      · exact red _ (Array.getElem_mem i.isLt) _ ha
      · obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hb
        have hj' : j < (Array.replicate cols.size ([] : Poly)).size := by
          simpa [Array.set!] using hj
        simp only [Array.set!, Array.getElem_setIfInBounds hj', Array.getElem_replicate]
        split <;> first | exact one | exact ValueField.reduced_nil _
    obtain ⟨out, run, piv, space⟩ := old.1.insert inv _ sz canonical
    have prefixEq : rowPrefix m h (augmentedColumn cols i) = v i := by
      funext j
      simp [v, rowPrefix, augmentedColumn, getElem!_pos, j.isLt,
        show j.val < h + cols.size by omega, len, Array.getElem_append_left]
    refine ⟨out, run, piv, ?_⟩
    rw [space, prefixEq, sup_assoc]
    exact old.2)
  refine ⟨out, run, piv, ?_⟩
  intro c hc
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hc
  apply (show all ≤ pivotSpan m h out.toList by simpa [remainingSpan] using cover)
  rw [show all = _ from remainingSpan_eq v (List.finRange cols.size)]
  exact Submodule.subset_span ⟨⟨j,hj⟩, List.mem_finRange _, rfl⟩

/-- Even when the input terms have insufficient rank, the ordinary target loop
returns. It either reaches the requested dimension or exhausts its input span. -/
theorem cuspTargets_complete {ts : Tables} {k p d dim : ℕ} {P : ProductColumn → Prop}
    {reader : ColumnReader (.ofOrder m ts)} (total : reader.Total)
    (inv : InvertsPivots m) (s : Span (.ofOrder m ts) d P) (cache : FourierCache (.ofOrder m ts)) :
    ∃ out cache', cuspTargets (.ofOrder m ts) reader
      k p d dim s 0 ⟨#[], by simp [TargetRows]⟩ cache = .ok (out,cache') ∧
      PivotBasis m (d+1) out.val ∧
      pivotSpan m (d+1) out.val.toList ≤ differenceColumnSpan m ts d k p s.terms ∧
      (out.val.size = dim ∨
        differenceColumnSpan m ts d k p s.terms ≤ pivotSpan m (d + 1) out.val.toList) := by
  let ctx := FourierContext.ofOrder m ts
  let col (i : Fin s.terms.size) := differenceRow k p
    (columnReference ctx s.terms[i] d p) (columnReference ctx s.terms[i] d 1)
  let v (i : Fin s.terms.size) := rowPrefix m (d+1) (col i)
  let S := differenceColumnSpan m ts d k p s.terms
  let I (is : List (Fin s.terms.size)) (rs : Echelon) := PivotBasis m (d+1) rs ∧
    pivotSpan m (d+1) rs.toList ≤ S ∧
      (rs.size = dim ∨ S ≤ pivotSpan m (d+1) rs.toList ⊔ remainingSpan v is)
  have all : remainingSpan v (List.finRange s.terms.size) = S := by
    rw [remainingSpan_eq]
    change span ℂ (v '' {i | i ∈ List.finRange s.terms.size}) = span ℂ (Set.range v)
    simp
  obtain ⟨out, cache', run, piv, sub, stop⟩ := cuspTargets_induction total s 0
    ⟨#[], by simp [TargetRows]⟩ I (by
      refine ⟨PivotBasis.empty, by
        change pivotSpan m (d + 1) [] ≤ S
        rw [pivotSpan_nil]
        exact bot_le, Or.inr ?_⟩
      simpa only [List.drop_zero, all] using (le_sup_right : S ≤ pivotSpan m (d+1) [] ⊔ S))
    (fun _ _ _ old eq => ⟨old.1,old.2.1,Or.inl eq⟩) (by
      intro i is rs old ne
      have len : d+1 ≤ (col i).size := by simp [col, differenceRow]
      have canon := differenceRow_reduced (columnReference_reduced m ts s.terms[i] d p)
        (columnReference_reduced m ts s.terms[i] d 1) k p
      obtain ⟨out, run, piv, space⟩ := old.1.insert inv (col i) len canon
      have entry : s.columns[i.val]! = columnReference ctx s.terms[i] d 1 := by
        simp [s.columns_eq, getElem!_pos, i.isLt, ctx]
      refine ⟨out, by rw [entry]; exact run, piv, ?_, Or.inr ?_⟩
      · rw [space]
        exact sup_le old.2.1 ((span_singleton_le_iff_mem _ _).mpr (subset_span ⟨i,rfl⟩))
      · rw [space, sup_assoc]
        exact old.2.2.resolve_left ne) cache
  exact ⟨out,cache',run,piv,sub,by simpa only [remainingSpan, sup_bot_eq] using stop⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
