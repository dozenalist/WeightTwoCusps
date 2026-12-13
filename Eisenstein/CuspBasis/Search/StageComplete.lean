module

public import Eisenstein.CuspBasis.Search.EchelonSpan
public import Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.EchelonSpan
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Certificate
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.CuspBasis.Search.RowSpace
import all Eisenstein.CuspBasis.Search.ReducedColumns

/-! Completeness of the augmented coordinate solve in the exhaustive search. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {m : ℕ} [NeZero m]
local notation "field" => ValueField.ofOrder m
local notation "val" => cyclotomicValue m

private def conditionMap (m h : ℕ) [NeZero m] (ts : Echelon) (ps : Array ℕ)
    (bounds : ∀ i : Fin ps.size, ps[i] < h) :
    (Fin h → ℂ) →ₗ[ℂ] (Fin (h + ps.size) → ℂ) where
  toFun x i := if hi : i.val < h then sweep m h ts.toList x ⟨_, hi⟩ else
    let j : Fin ps.size := ⟨i.val - h, by have := i.isLt; omega⟩
    x ⟨ps[j], bounds j⟩
  map_add' x y := by funext i; split <;> simp [*]
  map_smul' a x := by funext i; split <;> simp [*]

private theorem conditionMap_row {h : ℕ} (ts : Echelon) (ps : Array ℕ)
    (bounds : ∀ i : Fin ps.size, ps[i] < h) (piv : ReducedPivots m h ts.toList)
    (v : Column) (size : v.size = h) :
    conditionMap m h ts ps bounds (rowPrefix m h v) =
      rowPrefix m (h+ps.size) (conditionColumn field ts ps v) := by
  let r := residual field ts v
  have rsize : r.size = h := by
    apply le_antisymm
    · apply Array.foldl_induction (as := ts) (f := eliminate field) (fun _ w => w.size ≤ h) size.le
      intro i w hw
      simp only [eliminate]
      split
      · exact hw
      · exact (Array.size_zipWith ..).le.trans ((Nat.min_le_left ..).trans hw)
    · apply Array.foldl_induction (as := ts) (f := eliminate field) (fun _ w => h ≤ w.size) size.ge
      intro i w hw
      exact (eliminate_prefix (m := m) hw (piv.height _ (Array.getElem_mem_toList i.isLt))
        (piv.index _ (Array.getElem_mem_toList i.isLt))).1
  have hr : rowPrefix m h r = sweep m h ts.toList (rowPrefix m h v) := by
    simpa [r, residual] using fold_prefix ts.toList piv v size.ge
  funext i
  have ii := i.isLt
  change (if hi : i.val < h then _ else _) = val (r ++ ps.map (fun n => v[n]!))[i.val]!
  split
  · next hi => simp [← hr, rowPrefix, getElem!_pos, hi, rsize, ii]
  · next hi =>
      have hj : i.val - h < ps.size := by omega
      have hri : r.size ≤ i.val := by omega
      simp [rowPrefix, getElem!_pos, rsize, ii, Array.getElem_append_right hri]

/-- A target pivot row in the ordinary span gives a solution of its entire augmented system.
The low block imposes zero residual and the high block prescribes a unit pivot. -/
theorem pivotTarget_mem_conditionSpan {last : ℕ} (ts : Echelon) (cols : Array Column)
    (sizes : ∀ c ∈ cols, c.size = last + 1)
    (piv : ReducedPivots m (last + 1) ts.toList) (distinct : ts.toList.Nodup)
    (j : Fin ts.size)
    (mem : rowPrefix m (last + 1) ts[j].row ∈
      Submodule.span ℂ {x | ∃ c ∈ cols, x = rowPrefix m (last + 1) c}) :
    let ps := pivotDegrees last ts
    rowPrefix m (last + 1 + ps.size) (pivotTarget (last + 1) ps.size j.val) ∈
      Submodule.span ℂ {x | ∃ c ∈ cols,
        x = rowPrefix m (last + 1 + ps.size) (conditionColumn field ts ps c)} := by
  intro ps
  have sz : ps.size = ts.size := by simp [ps, pivotDegrees]
  have hp (l : Fin ps.size) : ps[l] = (ts[l.val]'(by simpa only [← sz] using l.isLt)).index := by
    have hl : l.val < ts.size := by simpa only [← sz] using l.isLt
    have hd := piv.index _ (Array.getElem_mem_toList hl)
    exact (Array.getElem_map (fun r : Pivot => min r.index last) (xs := ts) (i := l.val)
      (by simpa using hl)).trans (Nat.min_eq_left (by omega))
  have bound (l : Fin ps.size) : ps[l] < last + 1 := hp l ▸ piv.index _ (Array.getElem_mem_toList _)
  let f := conditionMap m (last + 1) ts ps bound
  have image : f (rowPrefix m (last + 1) ts[j].row) =
      rowPrefix m (last + 1 + ps.size) (pivotTarget (last + 1) ps.size j.val) := by
    funext i
    have hb := i.isLt
    have hj : j.val < ps.size := sz.symm ▸ j.isLt
    change (if hi : i.val < last + 1 then _ else _) = _
    split
    · next hi =>
        have eq := sweep_row ts.toList piv ts[j] (Array.getElem_mem_toList j.isLt)
        rw [eq]
        simp [rowPrefix, pivotTarget, getElem!_pos, hi, hb]
    · next hi =>
        let l : Fin ps.size := ⟨i.val-(last + 1), by omega⟩
        have hl : l.val < ps.size := l.isLt
        have hil : i.val = last + 1 + l.val := by dsimp [l]; omega
        have key : val ts[j].row[ps[l]]! = if l.val = j.val then 1 else 0 := by
          rw [hp]
          split
          · next he =>
              simpa [he, Fin.getElem_fin] using piv.monic _ (Array.getElem_mem_toList j.isLt)
          · next he =>
              apply piv.offDiagonal _ (Array.getElem_mem_toList j.isLt) _
                (Array.getElem_mem_toList _)
              intro e
              have e' := distinct.eq_of_getElem_eq (i := j.val) (j := l.val) (by simp)
                (by simpa [sz] using l.isLt) (by simpa only [Array.getElem_toList] using e)
              exact he e'.symm
        change val ts[j].row[ps[l]]! = _
        rw [key]
        simp [rowPrefix, pivotTarget, hil, getElem!_pos, hl, Array.getElem_append_right,
          Array.getElem_setIfInBounds, apply_ite, eq_comm]
  rw [← image]
  let S := Submodule.span ℂ {x | ∃ c ∈ cols,
      x = rowPrefix m (last + 1 + ps.size) (conditionColumn field ts ps c)}
  change rowPrefix m (last + 1) ts[j].row ∈ S.comap f
  refine Submodule.span_le.mpr ?_ mem
  rintro _ ⟨c,hc,rfl⟩
  exact Submodule.subset_span ⟨c,hc,conditionMap_row ts ps bound piv c (sizes c hc)⟩

/-- The vector of all sparse solutions exists exactly when each unit target can be solved. -/
theorem solveTargets_isSome_iff (f : ValueField) (rs : Echelon) (width h d n : ℕ) :
    (solveTargets f rs width h d n).isSome = true ↔
      ∀ j < n, (solveColumn f rs width (pivotTarget h d j)).isSome = true := by
  induction n with
  | zero => simp [solveTargets]
  | succ n ih =>
    rw [Nat.forall_lt_succ_right, ← ih]
    cases old : solveTargets f rs width h d n <;>
      cases new : solveColumn f rs width (pivotTarget h d n) <;>
      simp [solveTargets, old] <;> split <;> simp_all

private theorem reduced_pivotTarget (h d j : ℕ) : (field).ReducedColumn (pivotTarget h d j) := by
  have one : (field).Reduced [1] := ⟨by decide, by
    have hpos : 0 < (field).lower.length := by
      simpa [ValueField.ofOrder, TauCeti.length_cyclotomicCoeffs] using
        Nat.totient_pos.mpr (NeZero.pos m)
    exact hpos⟩
  intro x hx
  rcases Array.mem_append.mp hx with e | e
  · exact (Array.mem_replicate.mp e).2 ▸ (field).reduced_nil
  · rcases Array.mem_or_eq_of_mem_setIfInBounds e with e | rfl
    · exact (Array.mem_replicate.mp e).2 ▸ (field).reduced_nil
    · exact one

/-- The executable accepts all coordinates if the augmented pivot span contains every
prescribed right-hand side. The hypotheses concern the ordinary and reduced rows
and do not assume a successful coordinate solve. -/
theorem coordinates_isSome_of_mem {tables k p last} {P : ProductColumn → Prop}
    (s : Span (.ofOrder m tables) last P)
    (targets : {rs // TargetRows (.ofOrder m tables) k p last s.terms rs})
    (count : targets.val.size ≤ s.terms.size) (rows : Echelon)
    (reduced : ∀ r ∈ rows, (field).ReducedColumn r.row)
    (run : coordinateRows field (last + 1 + (pivotDegrees last targets.val).size)
      (s.columns.map (conditionColumn field targets.val (pivotDegrees last targets.val))) =
        .ok rows)
    (piv : ReducedPivots m (last + 1 + (pivotDegrees last targets.val).size) rows.toList)
    (mem : ∀ j < targets.val.size, let d := (pivotDegrees last targets.val).size
      rowPrefix m (last + 1 + d) (pivotTarget (last + 1) d j) ∈
        pivotSpan m (last + 1 + d) rows.toList) :
    (coordinates? s targets).toOption.join.isSome = true := by
  let d := (pivotDegrees last targets.val).size
  have good := (solveTargets_isSome_iff field rows s.terms.size (last + 1) d targets.val.size).2
    fun j hj => by
      let col := pivotTarget (last + 1) d j
      have size : col.size = last + 1 + d := by simp [col, pivotTarget]
      apply (solveColumn_isSome_iff_mem_of_reduced rows s.terms.size col (size ▸ piv)
        reduced (reduced_pivotTarget (m := m) (last + 1) d j)).2
      rw [size]
      exact mem j hj
  unfold coordinates?
  simp only [show ¬s.terms.size < targets.val.size from Nat.not_lt.mpr count, ite_false]
  split
  · next e hr => cases hr.symm.trans run
  · next rs hr =>
    cases hr.symm.trans run
    cases hs : solveTargets field rows s.terms.size (last + 1) d targets.val.size with
    | none => simp [hs] at good
    | some x =>
      change solveTargets (.ofOrder m tables : FourierContext).field rows s.terms.size (last + 1)
        (pivotDegrees last targets.val).size targets.val.size = some x at hs
      simp only [hs, pure, Except.pure, Except.toOption, Option.join_some, Option.isSome_some]

/-- Coordinates for the search targets follow from containment in the retained ordinary
span, provided elimination has preserved the span of the augmented equation columns. -/
theorem coordinates_isSome_of_ordinary_span {tables k p last} {P : ProductColumn → Prop}
    (s : Span (.ofOrder m tables) last P)
    (targets : {rs // TargetRows (.ofOrder m tables) k p last s.terms rs})
    (tp : ReducedPivots m (last + 1) targets.val.toList) (tn : targets.val.toList.Nodup)
    (count : targets.val.size ≤ s.terms.size)
    (mem : ∀ j : Fin targets.val.size, rowPrefix m (last + 1) targets.val[j].row ∈
      Submodule.span ℂ {x | ∃ c ∈ s.columns, x = rowPrefix m (last + 1) c})
    (rows : Echelon) (reduced : ∀ r ∈ rows, (field).ReducedColumn r.row) :
    let ps := pivotDegrees last targets.val
    let h := last + 1 + ps.size
    let eqs := s.columns.map (conditionColumn field targets.val ps)
    coordinateRows field h eqs = .ok rows →
    ReducedPivots m h rows.toList →
    (∀ c ∈ eqs, rowPrefix m h c ∈ pivotSpan m h rows.toList) →
    (coordinates? s targets).toOption.join.isSome = true := by
  intro ps h eqs run piv cover
  apply coordinates_isSome_of_mem s targets count rows reduced run piv
  intro j hj
  have sizes (c) (hc : c ∈ s.columns) : c.size = last + 1 := by
    rw [s.columns_eq] at hc
    obtain ⟨t,_,rfl⟩ := Array.mem_map.mp hc
    exact columnReference_size ..
  have rhs := pivotTarget_mem_conditionSpan targets.val s.columns sizes tp tn ⟨j,hj⟩ (mem ⟨j,hj⟩)
  refine Submodule.span_le.mpr ?_ rhs
  rintro _ ⟨c,hc,rfl⟩
  exact cover _ (Array.mem_map.mpr ⟨c,hc,rfl⟩)

/-- Once the first-pass retained columns give full target rank and the augmented
system has solutions, the ordinary branch returns a certified basis. -/
theorem searchStage_found_of_coordinates {ctx : FourierContext} {P : ProductColumn → Prop}
    (read : ColumnReader ctx) (k p last dim : ℕ)
    (terms : Array ProductColumn) (valid : ∀ c ∈ terms, P c)
    (widen translate : Bool) (tr : ∀ c, P c → P { c with prime := p })
    (cache₀ cache₁ cache₂ : FourierCache ctx)
    (s : {s : Span ctx last P // ∀ c ∈ (#[] : Array ProductColumn), c ∈ s.terms})
    (rs : {rs // TargetRows ctx k p last s.val.terms rs})
    (kept : extend ctx read last ⟨#[], #[], #[], by simp, by simp⟩ terms valid cache₀ =
      .ok (s, cache₁))
    (targets : cuspTargets ctx read k p last dim s.val 0 ⟨#[], by simp [TargetRows]⟩ cache₁ =
      .ok (rs, cache₂))
    (count : rs.val.size = dim) (solved : (coordinates? s.val rs).toOption.join.isSome = true) :
    ∃ xs cert, searchStage ctx read k p last dim terms widen translate P valid tr cache₀ =
      .ok (.found s.val xs rs.val cert, cache₂) := by
  cases e : coordinates? s.val rs with
  | error => simp [e, Except.toOption] at solved
  | ok o =>
    cases o with
    | none => simp [e, Except.toOption] at solved
    | some xs =>
      refine ⟨xs.val, ⟨xs.property.1.trans count, xs.property.2⟩, ?_⟩
      simp only [searchStage, bind, StateT.bind, Except.bind, kept, targets, count, ↓reduceDIte, e]
      rfl

/-- Before the exhaustive tier the ordinary search can widen whenever a full-rank solve
is unavailable. Total row insertion and total coordinate reduction suffice at that tier. -/
theorem searchStage_canWiden_isOk {ctx : FourierContext} {P : ProductColumn → Prop}
    (read : ColumnReader ctx) (k p last dim : ℕ) (terms : Array ProductColumn)
    (valid : ∀ c ∈ terms, P c) (translate : Bool) (tr : ∀ c, P c → P { c with prime := p })
    (cache₀ cache₁ cache₂ : FourierCache ctx)
    (s : {s : Span ctx last P // ∀ c ∈ (#[] : Array ProductColumn), c ∈ s.terms})
    (rs : {rs // TargetRows ctx k p last s.val.terms rs})
    (kept : extend ctx read last ⟨#[], #[], #[], by simp, by simp⟩ terms valid cache₀ =
      .ok (s, cache₁))
    (targets : cuspTargets ctx read k p last dim s.val 0 ⟨#[], by simp [TargetRows]⟩ cache₁ =
      .ok (rs, cache₂))
    (total : (coordinates? s.val rs).isOk = true) :
    (searchStage ctx read k p last dim terms true translate P valid tr cache₀).isOk = true := by
  by_cases count : rs.val.size = dim
  · cases e : coordinates? s.val rs with
    | error => simp [e, Except.isOk, Except.toBool] at total
    | ok o =>
      cases o <;>
        simp only [searchStage, bind, StateT.bind, Except.bind, kept, targets, count,
          ↓reduceDIte, e] <;> rfl
  · simp only [searchStage, bind, StateT.bind, Except.bind, kept, targets, count, ↓reduceDIte]
    rfl

private theorem bind_ne_widen {ctx : FourierContext} {P : ProductColumn → Prop}
    {k p last dim : ℕ} {α : Type} (x : SearchM ctx α)
    (f : α → SearchM ctx (Stage ctx k p last dim P)) (c out : FourierCache ctx)
    (safe : ∀ a c', f a c' ≠ .ok (.widen, out)) : (x >>= f) c ≠ .ok (.widen, out) := by
  cases run : x c with
  | error => simp [bind, StateT.bind, Except.bind, run]
  | ok v => simpa only [bind, StateT.bind, Except.bind, run] using safe v.1 v.2

/-- At the last tier the only successful return of `searchStage` is a found basis. -/
theorem searchStage_final_ne_widen {ctx : FourierContext} {P : ProductColumn → Prop}
    (read : ColumnReader ctx) (k p last dim : ℕ) (terms : Array ProductColumn)
    (valid : ∀ c ∈ terms, P c) (translate : Bool) (tr : ∀ c, P c → P { c with prime := p })
    (cache out : FourierCache ctx) :
    searchStage ctx read k p last dim terms false translate P valid tr cache ≠
      .ok (.widen, out) := by
  have throwBind {α β : Type} (msg : String) (f : α → SearchM ctx β) (c : FourierCache ctx) :
      ((throw msg : SearchM ctx α) >>= f) c = .error msg := rfl
  unfold searchStage
  simp only [Bool.false_eq_true, ite_false]
  repeat first
    | solve | rw [throwBind]; intro e; cases e
    | refine bind_ne_widen _ _ _ _ ?_; intro a c
    | split
    | solve | intro bad; cases bad

/-- On the final field tier, exhaustive success rules out an error regardless of
which preferred subset the search tries first. -/
theorem searchCatalogueStage_isOk_of_exhaustive {ctx : FourierContext} {P : ProductColumn → Prop}
    (read : ColumnReader ctx) {k : ℕ} (hk : 3 ≤ k) (p last dim : ℕ)
    (products : Array {c // P c}) (singles pairs : Unit → Array {c // P c})
    (translate : Bool) (tr : ∀ c, P c → P { c with prime := p }) (cache : FourierCache ctx)
    (valid : ∀ c ∈ ((pairs () ++ singles ()).map Subtype.val), P c)
    (exhaustive : (searchStage ctx read k p last dim ((pairs () ++ singles ()).map Subtype.val)
      false translate P valid tr cache).isOk = true) :
    (searchCatalogueStage ctx read k p last dim products singles false translate tr
      (some pairs) cache).isOk = true := by
  simp only [searchCatalogueStage, Bool.false_or, decide_eq_false (by omega : ¬k < 3),
    Bool.false_eq_true, ite_false]
  split <;> try rfl
  split <;> first | rfl | exact exhaustive

/-- The successful final catalogue run returns a basis, including when either
of the two preferred attempts happens to succeed before the exhaustive one. -/
theorem searchCatalogueStage_found_of_exhaustive {ctx : FourierContext} {P : ProductColumn → Prop}
    (read : ColumnReader ctx) {k : ℕ} (hk : 3 ≤ k) (p last dim : ℕ)
    (products : Array {c // P c}) (singles pairs : Unit → Array {c // P c})
    (translate : Bool) (tr : ∀ c, P c → P { c with prime := p }) (cache : FourierCache ctx)
    (valid : ∀ c ∈ ((pairs () ++ singles ()).map Subtype.val), P c)
    (exhaustive : (searchStage ctx read k p last dim ((pairs () ++ singles ()).map Subtype.val)
      false translate P valid tr cache).isOk = true) :
    ∃ s xs rs cert out, searchCatalogueStage ctx read k p last dim products singles false
      translate tr (some pairs) cache = .ok (.found s xs rs cert,out) := by
  have done := searchCatalogueStage_isOk_of_exhaustive read hk p last dim products singles pairs
    translate tr cache valid exhaustive
  cases e : searchCatalogueStage ctx read k p last dim products singles false translate tr
      (some pairs) cache with
  | error => simp [e, Except.isOk, Except.toBool] at done
  | ok v =>
    obtain ⟨st,out⟩ := v
    cases st with
    | found s xs rs cert => exact ⟨_,_,_,_,_,rfl⟩
    | widen =>
      simp only [searchCatalogueStage, Bool.false_or, decide_eq_false (by omega : ¬k < 3),
        Bool.false_eq_true, ite_false, StateT.run] at e
      split at e
      · next _ v h =>
          cases e
          exact (searchStage_final_ne_widen _ _ _ _ _ _ _ _ _ _ _ h).elim
      · split at e
        · next _ v h =>
            cases e
            exact (searchStage_final_ne_widen _ _ _ _ _ _ _ _ _ _ _ h).elim
        · exact (searchStage_final_ne_widen _ _ _ _ _ _ _ _ _ _ _ e).elim

end WeightTwoCusps.Eisenstein.CuspBasis.Search
