module

public import Eisenstein.CuspBasis.Search.PivotRank
public import Eisenstein.CuspBasis.Search.ColumnNormalForm
public import Eisenstein.CuspBasis.Search.TargetLoop
import all Eisenstein.CuspBasis.Search.PivotRank
import all Eisenstein.CuspBasis.Search.TargetLoop

/-! Completeness of the ordinary column-selection loop. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private theorem finishForIn {α β : Type} {ctx : FourierContext}
    (goal : β → Prop) (inv : List α → β → Prop) (xs : List α)
    (empty : ∀ b, inv [] b → goal b)
    (b : β) (init : inv xs b) (cache : FourierCache ctx)
    (step : (x : α) → x ∈ xs → β → SearchM ctx (ForInStep β))
    (advance : ∀ x (hx : x ∈ xs) tail s cache', inv (x :: tail) s →
      ∃ u t, step x hx s cache' = .ok (u, t) ∧
        match u with | .done e => goal e | .yield e => inv tail e) :
    ∃ e c, (forIn' xs b step : SearchM ctx β) cache = .ok (e, c) ∧ goal e := by
  induction xs generalizing b cache with
  | nil => exact ⟨_, _, rfl, empty _ init⟩
  | cons x xs ih =>
    obtain ⟨u, t, hu, h⟩ := advance x List.mem_cons_self xs b cache init
    rw [List.forIn'_cons]
    cases u with
    | done e => exact ⟨e, t, by change (step x _ b cache >>= _) = _; rw [hu]; rfl, h⟩
    | yield e =>
      obtain ⟨o, c, ho, hg⟩ := ih e h t (fun y hy => step y (List.mem_cons_of_mem x hy))
        (fun y hy => advance y (List.mem_cons_of_mem x hy))
      exact ⟨o, c, by change (step x _ b cache >>= _) = _; rw [hu]; exact ho, hg⟩

private theorem remainingSpan_push {α : Type} {h : ℕ} (v : α → Fin h → ℂ)
    (xs : Array α) (x : α) :
    remainingSpan v (xs.push x).toList = remainingSpan v xs.toList ⊔ Submodule.span ℂ {v x} := by
  rw [Array.toList_push]
  induction xs.toList with
  | nil => simp [remainingSpan]
  | cons a l ih => simp only [List.cons_append, remainingSpan, ih, sup_assoc]

variable {m : ℕ} [NeZero m]

/-- The kept terms form a basis of the span of all candidate prefixes. -/
structure ExtendResult {ts : Tables} {P : ProductColumn → Prop} {last : ℕ}
    (s : Span (.ofOrder m ts) last P) (cs : Array ProductColumn) : Prop where
  basis : PivotBasis m (last + 1) s.rows
  count : s.terms.size = s.rows.size
  fromCandidates : ∀ c ∈ s.terms, c ∈ cs
  keptSpan : remainingSpan (fun c => rowPrefix m (last + 1)
    (columnReference (.ofOrder m ts) c last 1)) s.terms.toList =
      pivotSpan m (last + 1) s.rows.toList
  complete : pivotSpan m (last + 1) s.rows.toList = remainingSpan (fun c => rowPrefix m (last + 1)
    (columnReference (.ofOrder m ts) c last 1)) cs.toList

private theorem listForIn {α β : Type} {M : Type → Type} [Monad M]
    (xs : Array α) (b : β) (f : (x : α) → x ∈ xs → β → M (ForInStep β)) :
    forIn' xs b f = forIn' xs.toList b (fun x h => f x (by simpa using h)) := by
  rw [Array.forIn'_toList]

open Classical in
theorem extend_complete_of_insert (ts : Tables) (last : ℕ) {P : ProductColumn → Prop}
    (cs : Array ProductColumn) (valid : ∀ c ∈ cs, P c)
    (cache : FourierCache (.ofOrder m ts))
    {reader : ColumnReader (.ofOrder m ts)} (total : reader.Total)
    (insert : ∀ (rows : Echelon) (c : ProductColumn), PivotBasis m (last + 1) rows →
      let v := columnReference (.ofOrder m ts) c last 1
      ∃ out, insertColumn (.ofOrder m) (last + 1) rows v = .ok out ∧
        PivotBasis m (last + 1) out ∧
        pivotSpan m (last + 1) out.toList = pivotSpan m (last + 1) rows.toList ⊔
          Submodule.span ℂ {rowPrefix m (last + 1) v} ∧
        (if rowPrefix m (last + 1) v ∈ pivotSpan m (last + 1) rows.toList
         then out.size = rows.size else out.size = rows.size + 1)) :
    ∃ (s : {s : Span (.ofOrder m ts) last P // ∀ c ∈ (#[] : Array ProductColumn), c ∈ s.terms})
      (cache' : FourierCache (.ofOrder m ts)), extend (.ofOrder m ts) reader last
        ⟨#[], #[], #[], by simp, by simp⟩ cs valid cache = .ok (s, cache') ∧
      ExtendResult (m := m) s.val cs := by
  classical
  let ctx := FourierContext.ofOrder m ts
  let v := fun c => rowPrefix m (last + 1) (columnReference ctx c last 1)
  let space := fun rs : Echelon => pivotSpan m (last + 1) rs.toList
  let B := {s : Span ctx last P // ∀ c ∈ (#[] : Array ProductColumn), c ∈ s.terms}
  let inv := fun (todo : List ProductColumn) (s : B) =>
    PivotBasis m (last + 1) s.val.rows ∧ s.val.terms.size = s.val.rows.size ∧
    (∀ c ∈ s.val.terms, c ∈ cs) ∧ remainingSpan v s.val.terms.toList = space s.val.rows ∧
    space s.val.rows ⊔ remainingSpan v todo = remainingSpan v cs.toList
  have done' (b : B) (hb : inv [] b) : ExtendResult (m := m) b.val cs :=
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, by simpa [remainingSpan] using hb.2.2.2.2⟩
  unfold extend
  simp only [bind_pure, listForIn cs]
  apply finishForIn (fun s : B => ExtendResult (m := m) s.val cs) inv _ done'
  · refine ⟨PivotBasis.empty, rfl, by simp, ?_, ?_⟩ <;> simp [space, pivotSpan_nil, remainingSpan]
  · intro c hc tail b cache' hb
    obtain ⟨basis, count, subset, kept, completes⟩ := hb
    have hc' : c ∈ cs := by simpa using hc
    by_cases full : b.val.rows.size = last + 1
    · have top : space b.val.rows = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [← basis.rank, full, Module.finrank_pi, Fintype.card_fin]
      refine ⟨.done b, cache', ?_, done' b ⟨basis, count, subset, kept, ?_⟩⟩
      · simp [full, pure, StateT.pure, Except.pure]
      · simpa [top, remainingSpan] using completes
    · obtain ⟨out, run, result, spanEq, sizeEq⟩ := insert b.val.rows c basis
      obtain ⟨nextCache, read⟩ := total c last 1 cache'
      have lifted (z : FourierCache ctx) :
          (liftM (insertColumn ctx.field (last + 1) b.val.rows (columnReference ctx c last 1)) :
            SearchM ctx Echelon) z = .ok (out, z) := by
        change (insertColumn (ValueField.ofOrder m) (last + 1) b.val.rows
          (columnReference ctx c last 1) >>= fun rs => pure (rs, z)) = _
        rw [run]
        rfl
      have eq : space out = space b.val.rows ⊔ Submodule.span ℂ {v c} := spanEq
      change (if v c ∈ space b.val.rows then out.size = b.val.rows.size
        else out.size = b.val.rows.size + 1) at sizeEq
      by_cases mem : v c ∈ space b.val.rows
      · have sz : out.size = b.val.rows.size := by simpa [mem] using sizeEq
        have absorb : space b.val.rows ⊔ Submodule.span ℂ {v c} = space b.val.rows :=
          sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
        refine ⟨.yield b, nextCache, ?_, basis, count, subset, kept, ?_⟩
        · simp [full, bind, StateT.bind, read, lifted, sz, ctx,
            Except.bind, pure, StateT.pure, Except.pure]
        · simpa only [remainingSpan, ← sup_assoc, absorb] using completes
      · have sz : out.size = b.val.rows.size + 1 := by simpa [mem] using sizeEq
        have gt : b.val.rows.size < out.size := by omega
        refine ⟨.yield ⟨⟨b.val.terms.push c, b.val.columns.push (columnReference ctx c last 1), out,
          by rw [b.val.columns_eq, Array.map_push], fun t ht =>
            (Array.mem_push.mp ht).elim (b.val.admissible _) (fun e => e ▸ valid c hc')⟩, by simp⟩,
          nextCache, ?_, result, ?_, ?_, ?_, ?_⟩
        · simp [full, bind, StateT.bind, read, lifted, gt, ctx,
            Except.bind, pure, StateT.pure, Except.pure]
        · simp [sz, count]
        · intro t ht
          exact (Array.mem_push.mp ht).elim (subset _) (fun e => e ▸ hc')
        · simpa only [remainingSpan_push, kept] using eq.symm
        · simpa only [remainingSpan, eq, sup_assoc] using completes

end WeightTwoCusps.Eisenstein.CuspBasis.Search
