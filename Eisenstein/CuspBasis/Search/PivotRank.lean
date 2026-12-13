module

public import Eisenstein.CuspBasis.Search.EchelonSpan
import all Eisenstein.CuspBasis.Search.EchelonSpan
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank accounting for checked insertions, including early termination at full rank. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search
open Module Submodule

variable {m h : ℕ} [NeZero m]

@[simp] theorem pivotSpan_nil : pivotSpan m h [] = ⊥ := by
  unfold pivotSpan
  rw [show {x | ∃ p ∈ ([] : List Pivot), x = rowPrefix m h p.row} = ∅ by ext; simp,
    Submodule.span_empty]

structure PivotBasis (m h : ℕ) [NeZero m] (rs : Echelon) : Prop where
  pivots : ReducedPivots m h rs.toList
  canonical : ∀ r ∈ rs, (ValueField.ofOrder m).ReducedColumn r.row
  rank : rs.size = finrank ℂ (pivotSpan m h rs.toList)

theorem PivotBasis.empty : PivotBasis m h #[] := by
  refine ⟨⟨by simp, by simp, by simp, by simp⟩, by simp, ?_⟩
  change 0 = finrank ℂ (pivotSpan m h [])
  rw [pivotSpan_nil]
  simp

theorem PivotBasis.afterInsert {rs out : Echelon} (prev : PivotBasis m h rs)
    (pivots : ReducedPivots m h out.toList)
    (canonical : ∀ r ∈ out, (ValueField.ofOrder m).ReducedColumn r.row)
    (v : Fin h → ℂ)
    (spanEq : pivotSpan m h out.toList = pivotSpan m h rs.toList ⊔ Submodule.span ℂ {v})
    (sizeIn : v ∈ pivotSpan m h rs.toList → out.size = rs.size)
    (sizeOut : v ∉ pivotSpan m h rs.toList → out.size = rs.size + 1) : PivotBasis m h out := by
  refine ⟨pivots, canonical, ?_⟩
  rw [spanEq]
  by_cases member : v ∈ pivotSpan m h rs.toList
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr member),
      sizeIn member, prev.rank]
  · rw [finrank_sup_span_singleton member, sizeOut member, prev.rank]

theorem PivotBasis.distinct {rs : Echelon} (basis : PivotBasis m h rs) : rs.toList.Nodup := by
  let v (i : Fin rs.size) := rowPrefix m h rs[i].row
  have spans : Submodule.span ℂ (Set.range v) = pivotSpan m h rs.toList := by
    unfold pivotSpan
    congr 1
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, Array.getElem_mem_toList i.isLt, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hr)
      exact ⟨⟨i,hi⟩, rfl⟩
  have li : LinearIndependent ℂ v := linearIndependent_iff_card_eq_finrank_span.mpr (by
    change Fintype.card (Fin rs.size) = finrank ℂ (Submodule.span ℂ (Set.range v))
    rw [Fintype.card_fin, spans, basis.rank])
  apply List.nodup_iff_injective_get.mpr
  intro i j eq
  exact li.injective (congrArg (fun r : Pivot => rowPrefix m h r.row) eq)

/-- Span of a list of remaining input vectors. -/
def remainingSpan {ι : Type*} (v : ι → Fin h → ℂ) : List ι → Submodule ℂ (Fin h → ℂ)
  | [] => ⊥
  | i :: is => Submodule.span ℂ {v i} ⊔ remainingSpan v is

theorem remainingSpan_eq {ι : Type*} (v : ι → Fin h → ℂ) (is : List ι) :
    remainingSpan v is = Submodule.span ℂ (v '' {i | i ∈ is}) := by
  induction is with
  | nil => simp [remainingSpan]
  | cons i is ih =>
    rw [remainingSpan, ih, ← Submodule.span_union]
    congr 1
    ext x
    simp [Set.mem_image, eq_comm]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
