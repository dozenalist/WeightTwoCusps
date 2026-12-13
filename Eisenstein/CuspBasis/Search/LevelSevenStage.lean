module

public import Eisenstein.CuspBasis.Search.LevelSevenColumns
public import Eisenstein.CuspBasis.Search.LevelSevenPrimitive
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.CheckedReduction
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.Certificate

/-! # Verifying the first stage of the weight-four search at level seven

The ordinary columns give a three-dimensional span. A single Hecke
difference supplies the pivot for the unique normalized cusp form.
-/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Products, sparse coordinates, and pivot order of a completed stage. -/
def stageSelection {ctx : FourierContext} {k p d dim} {P : ProductColumn → Prop}
    (search : SearchM ctx (Stage ctx k p d dim P)) (cache : FourierCache ctx) :
    Option (Array ProductColumn × Array Coordinates × Array ℕ) :=
  match search cache with
  | .ok (.found s xs targets _, _) => some (s.terms, xs, pivotDegrees d targets)
  | _ => none

theorem catalogueStage_of_stage {ctx : FourierContext} {P : ProductColumn → Prop}
    (read : ColumnReader ctx) (k p d dim : Nat) (products : Array {c // P c})
    (singles : Unit → Array {c // P c}) (canWiden allowTranslates : Bool)
    (tr : ∀ c, P c → P { c with prime := p }) (extra : Option (Unit → Array {c // P c}))
    (cache : FourierCache ctx) (valid : ∀ c ∈ products.map Subtype.val, P c)
    {out : Array ProductColumn × Array Coordinates × Array Nat}
    (h : stageSelection (searchStage ctx read k p d dim (products.map Subtype.val)
      canWiden allowTranslates P valid tr) cache = some out) :
    stageSelection (searchCatalogueStage ctx read k p d dim products singles
      canWiden allowTranslates tr extra) cache = some out := by
  unfold stageSelection at h ⊢
  unfold searchCatalogueStage
  cases eq : (searchStage ctx read k p d dim (products.map Subtype.val)
    canWiden allowTranslates P valid tr).run cache with
  | error => change searchStage _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at eq; simp only [eq] at h; cases h
  | ok pair =>
    change searchStage _ _ _ _ _ _ _ _ _ _ _ _ _ = _ at eq
    simpa only [StateT.run, eq] using h

namespace SevenFour

abbrev ctx := FourierContext.ofOrder 6 sevenPrimitiveTables
def selectedTerms := #[p1, p2, p5]
def coordinates : Array Coordinates := #[#[(1, [4]), (3, [-8, 3])]]
def stageData : Array ProductColumn × Array Coordinates × Array ℕ :=
  (selectedTerms, coordinates, #[1])

def read : ReferenceReader ctx :=
  let h := columns sevenPrimitiveTables sevenTables_one (sevenTables_at 1) (sevenTables_at 2)
    (sevenTables_at 3)
  let base : ReferenceReader ctx := fun _ _ _ => ⟨_, rfl⟩
  let r := withReferenceEntry base _ _ _ _ h.1
  let r := withReferenceEntry r _ _ _ _ h.2.1
  let r := withReferenceEntry r _ _ _ _ h.2.2.1
  let r := withReferenceEntry r _ _ _ _ h.2.2.2.1
  let r := withReferenceEntry r _ _ _ _ h.2.2.2.2.1
  withReferenceEntry r _ _ _ _ h.2.2.2.2.2

theorem iterateArray {α β : Type} {m : Type → Type} [Monad m]
    (xs : Array α) (b : β) (f : (a : α) → a ∈ xs → β → m (ForInStep β)) :
    Array.forIn' xs b f = forIn' xs.toList b (fun a h s => f a (by simpa using h) s) := by
  rw [Array.forIn'_toList]
  rfl

attribute [local cbv_eval] forInRange_eq_list reflectiveMap reflectiveRange iterateArray
attribute [local cbv_opaque] cacheAfterColumn

def initial (P : ProductColumn → Prop) : Span ctx 2 P :=
  ⟨#[], #[], #[], by simp, by simp⟩

set_option maxHeartbeats 1800000 in
-- Reduce all ordinary columns and check the three independent ones in encounter order.
set_option maxRecDepth 16384 in
private theorem ordinary {P : ProductColumn → Prop} (valid : ∀ c ∈ terms, P c)
    (cache : FourierCache ctx) :
    (((extend ctx (readerWithCache read) 2 (initial P) terms valid).run cache).toOption.map
      (fun (out, _) => (out.val.terms, out.val.columns))) =
      some (selectedTerms, #[ord1, ord2, ord5]) := by
  cbv

-- These successful-case equations preserve the equality proof carried by each solver row.
set_option linter.auxLemma false in
private theorem cuspMatch {β : Sort _} {x : Except String Echelon} {v}
    (hv : x = .ok v) (bad : (e : String) → x = .error e → β)
    (good : (r : Echelon) → x = .ok r → β) :
    cuspTargets.match_1 (fun _ => β) x bad good = good v hv := by
  subst x
  rfl

private def targets : Echelon := #[⟨1, #[[], [1], [-2, 2]]⟩]

set_option maxHeartbeats 1200000 in
-- Normalizing the Hecke difference evaluates the inverse of its cyclotomic pivot.
private theorem insert_firstDifference :
    insertColumn ctx.field 3 #[] (differenceRow 4 29 hecke1 ord1) = .ok targets := by
  cbv

set_option maxHeartbeats 1500000 in
-- Unfold the column reader and target loop through the first successful pivot.
set_option maxRecDepth 16384 in
private theorem target {P : ProductColumn → Prop} (s : Span ctx 2 P) (ht : s.terms = selectedTerms)
    (hc : s.columns = #[ord1, ord2, ord5]) (cache : FourierCache ctx) :
    (((cuspTargets ctx (readerWithCache read) 4 29 2 1 s 0 ⟨#[], by simp [TargetRows]⟩).run
      cache).toOption.map (fun (out, _) => out.val)) = some targets := by
  obtain ⟨ts, vs, rs, eq, valid⟩ := s
  change ts = selectedTerms at ht
  change vs = #[ord1, ord2, ord5] at hc
  subst ts
  subst vs
  have inds : (List.finRange selectedTerms.size).drop 0 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl

  unfold cuspTargets
  simp only [StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, inds]
  dsimp only [forIn, forIn', List.forIn', List.forIn'.loop, bind, StateT.bind, pure,
    StateT.pure, Except.bind, Except.pure]

  simp only [show ((#[] : Echelon).size == 1) = false from rfl, Bool.false_eq_true,
    ite_false, StateT.bind, readerWithCache, bind, Except.bind]

  have insert : insertColumn ctx.field (2 + 1) #[]
      (differenceRow 4 29 (read selectedTerms[0] 2 29).val #[ord1, ord2, ord5][0]!) =
      .ok targets := insert_firstDifference
  simp only [cuspMatch insert]
  rfl

set_option linter.auxLemma false in
private theorem augMatch {β : Sort _} {x : Except String Echelon} {v}
    (hv : x = .ok v) (bad : (e : String) → x = .error e → β)
    (good : (r : Echelon) → x = .ok r → β) :
    augmentedRows.match_1 (fun _ => β) x bad good = good v hv := by
  subst x
  rfl

-- Three retained columns, with three Sturm equations and the monic pivot equation.
private def eqs : Array Column := #[#[[], [], [2, -3/4], [1/4]],
  #[[-3/28, 1/28], [], [-3/28, 2/7], [-5/28, 1/7]], #[[], [], [1], []]]
private def second : Pivot := ⟨2, #[[], [], [1], [5/49, 3/49], [20/49, 12/49], [], []]⟩
private def row0 : Pivot := ⟨0, #[[1], [], [], [79/49, -31/49], [-76/49, 72/49], [-8, -4], []]⟩
private def rows1 : Echelon := #[second]
private def rows2 : Echelon := #[row0, second]
private def rows3 : Echelon := #[⟨0, #[[1], [], [], [], [-8, 4], [-8, -4], [11, -8]]⟩,
  ⟨2, #[[], [], [1], [], [], [], [1]]⟩, ⟨3, #[[], [], [], [1], [4], [], [-8, 3]]⟩]

private theorem i1 :
    insertColumn ctx.field 4 #[] (augmentedColumn eqs ⟨0, by decide⟩) = .ok rows1 := by cbv
private theorem i2 :
    insertColumn ctx.field 4 rows1 (augmentedColumn eqs ⟨1, by decide⟩) = .ok rows2 := by cbv
private theorem i3 :
    insertColumn ctx.field 4 rows2 (augmentedColumn eqs ⟨2, by decide⟩) = .ok rows3 := by cbv
private theorem reduced : coordinateRows ctx.field 4 eqs = .ok rows3 := by
  have inds : List.finRange eqs.size = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := rfl
  unfold coordinateRows augmentedRows
  simp only [inds, List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure,
    Functor.map, Except.map]
  simp only [augMatch i1, augMatch i2, augMatch i3]

private def rhs : Column := #[[4], [], [-8, 3]]
private theorem solveCol : solveColumn ctx.field rows3 3 (pivotTarget 3 1 0) = some rhs := by cbv
private theorem solveTargets_eq :
    (solveTargets ctx.field rows3 3 3 1 1).map Subtype.val = some coordinates := by
  unfold solveTargets
  simp only [solveTargets, bind, Option.bind, pure]
  split
  next h => cases h.symm.trans solveCol
  next v h =>
    cases h.symm.trans solveCol
    cbv

set_option maxHeartbeats 1800000 in
-- Evaluate the three augmented columns and identify the result of the coordinate solver.
set_option maxRecDepth 16384 in
private theorem solved {P : ProductColumn → Prop} (s : Span ctx 2 P)
    (t : {rs // TargetRows ctx 4 29 2 s.terms rs})
    (ht : s.terms = selectedTerms) (hc : s.columns = #[ord1, ord2, ord5])
    (hr : t.val = targets) :
    ((coordinates? s t).toOption.join.map Subtype.val) = some coordinates := by
  obtain ⟨ts, vs, rs, eq, valid⟩ := s
  change ts = selectedTerms at ht
  change vs = #[ord1, ord2, ord5] at hc
  subst ts
  subst vs
  obtain ⟨tr, h⟩ := t
  change tr = targets at hr
  subst tr
  have cols :
      #[ord1, ord2, ord5].map (conditionColumn ctx.field targets (pivotDegrees 2 targets)) =
        eqs := by cbv
  have ps : (pivotDegrees 2 targets).size = 1 := by cbv
  have red : coordinateRows ctx.field (2 + 1 + (pivotDegrees 2 targets).size)
      (#[ord1, ord2, ord5].map (conditionColumn ctx.field targets (pivotDegrees 2 targets))) =
      .ok rows3 := by
    rw [cols, ps]
    exact reduced
  unfold coordinates?
  simp only [show ¬selectedTerms.size < targets.size by decide, ite_false]
  split
  next e h => cases h.symm.trans red
  next rs h =>
    cases h.symm.trans red
    have answer : (solveTargets ctx.field rows3 selectedTerms.size (2 + 1)
        (pivotDegrees 2 targets).size targets.size).map Subtype.val = some coordinates := by
      rw [ps]
      exact solveTargets_eq
    cases e : solveTargets ctx.field rows3 selectedTerms.size (2 + 1) (pivotDegrees 2 targets).size
        targets.size with
    | none => simp only [e, Option.map_none] at answer; cases answer
    | some x =>
      simp only [e, Option.map_some, Option.some.injEq] at answer
      simp only [pure, Except.pure, Except.toOption, Option.join_some, Option.map_some, answer]

/-- The first tier selects the same normalized row for either translate flag.
The initial cache may contain results from a previous tier. -/
theorem stage {P : ProductColumn → Prop} (valid : ∀ c ∈ terms, P c)
    (tr : ∀ c, P c → P { c with prime := 29 }) (canWiden allowTranslates : Bool)
    (cache : FourierCache ctx) :
    stageSelection (searchStage ctx (fun c d q => checkedFourierColumn ctx c d q)
      4 29 2 1 terms canWiden allowTranslates P valid tr) cache = some stageData := by
  rw [← readerWithCache_eq read]
  have ho := ordinary valid cache
  cases e₁ : (extend ctx (readerWithCache read) 2 (initial P) terms valid).run cache with
  | error => simp [e₁, Except.toOption] at ho
  | ok pair =>
    obtain ⟨s, cache₁⟩ := pair
    simp only [e₁, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
    have hr := target s.val ho.1 ho.2 cache₁
    cases e₂ : (cuspTargets ctx (readerWithCache read) 4 29 2 1 s.val 0
      ⟨#[], by simp [TargetRows]⟩).run cache₁ with
    | error => simp [e₂, Except.toOption] at hr
    | ok pair =>
      obtain ⟨rs, cache₂⟩ := pair
      simp only [e₂, Except.toOption, Option.map_some, Option.some.injEq] at hr
      have hsize : rs.val.size = 1 := by rw [hr]; rfl
      have hs := solved s.val rs ho.1 ho.2 hr
      cases e₃ : coordinates? s.val rs with
      | error => simp [e₃, Except.toOption] at hs
      | ok coords =>
        cases coords with
        | none => simp [e₃, Except.toOption] at hs
        | some xs =>
          simp only [e₃, Except.toOption, Option.join_some, Option.map_some,
            Option.some.injEq] at hs
          change extend ctx (readerWithCache read) 2 (initial P) terms valid cache = _ at e₁
          change cuspTargets ctx (readerWithCache read) 4 29 2 1 s.val 0 _ cache₁ = _ at e₂
          unfold initial at e₁
          simp only [stageSelection, searchStage, bind, StateT.bind, Except.bind, e₁, e₂,
            hsize, ↓reduceDIte, e₃]
          change some (s.val.terms, xs.val, pivotDegrees 2 rs.val) = some stageData
          have piv : pivotDegrees 2 targets = #[1] := by cbv
          exact congrArg some
            (Prod.ext ho.1 (Prod.ext hs ((congrArg (pivotDegrees 2) hr).trans piv)))

theorem catalogueStage {P : ProductColumn → Prop}
    (products : Array {c // P c}) (cols : products.map Subtype.val = terms)
    (singles : Unit → Array {c // P c}) (canWiden allowTranslates : Bool)
    (tr : ∀ c, P c → P { c with prime := 29 }) (extra : Option (Unit → Array {c // P c}))
    (cache : FourierCache ctx) :
    stageSelection (searchCatalogueStage ctx (fun c d q => checkedFourierColumn ctx c d q) 4 29 2 1
      products singles canWiden allowTranslates tr extra) cache = some stageData := by
  have valid : ∀ c ∈ products.map Subtype.val, P c := by
    intro c h
    obtain ⟨t, _, rfl⟩ := Array.mem_map.mp h
    exact t.property
  apply catalogueStage_of_stage _ _ _ _ _ _ _ _ _ _ _ _ valid
  revert valid
  rw [cols]
  exact fun v => stage v tr canWiden allowTranslates cache

end SevenFour
end WeightTwoCusps.Eisenstein.CuspBasis.Search
