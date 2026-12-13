module

public import Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Fourier

/-! Total-correctness induction for the target loop, including its early exit. -/

public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- A reader may update its cache, but must return the specified column on every call. -/
def ColumnReader.Total {ctx : FourierContext} (read : ColumnReader ctx) : Prop :=
  ∀ c d q z, ∃ z', read c d q z = .ok (⟨columnReference ctx c d q, rfl⟩, z')

theorem checkedFourierColumn_total (ctx : FourierContext) :
    ColumnReader.Total (ctx := ctx) (fun c l q => checkedFourierColumn ctx c l q) :=
  fun c d q z => ⟨_, checkedFourierColumn_run ctx c d q z⟩

set_option linter.auxLemma false in
private def onInsert {α : Type} (x : Except String Echelon)
    (bad : String → α) (good : (r : Echelon) → x = .ok r → α) : α :=
  cuspTargets.match_1 (fun _ => α) x (fun e _ => bad e) good

private theorem onInsert_ok {α : Type} {x : Except String Echelon} {r : Echelon}
    (eq : x = .ok r) (bad : String → α) (good : (o : Echelon) → x = .ok o → α) :
    onInsert x bad good = good r eq := by subst x; rfl

theorem cuspTargets_induction {ctx : FourierContext} {k p last dim : ℕ}
    {P : ProductColumn → Prop} {read : ColumnReader ctx} (total : read.Total)
    (s : Span ctx last P) (start : ℕ)
    (known : {rs // TargetRows ctx k p last s.terms rs})
    (I : List (Fin s.terms.size) → Echelon → Prop)
    (base : I ((List.finRange s.terms.size).drop start) known.val)
    (stop : ∀ i is rs, I (i :: is) rs → rs.size = dim → I [] rs)
    (step : ∀ i is rs, I (i :: is) rs → rs.size ≠ dim →
      ∃ out, insertColumn ctx.field (last + 1) rs
        (differenceRow k p (columnReference ctx s.terms[i] last p) s.columns[i.val]!) =
          .ok out ∧ I is out)
    (cache : FourierCache ctx) :
    ∃ out cache', cuspTargets ctx read k p last dim s start known cache =
      .ok (out, cache') ∧ I [] out.val := by
  let R := {rs // TargetRows ctx k p last s.terms rs}
  let next (i : Fin s.terms.size) (rs : R) : SearchM ctx (ForInStep R) := do
    if rs.val.size == dim then return .done rs
    let c := s.terms[i]
    let w ← read c last p
    let v := differenceRow k p w.val s.columns[i.val]!
    onInsert (insertColumn ctx.field (last+1) rs.val v) (fun e => throw e) (fun t eq => do
      have src : DifferenceSource ctx k p last s.terms v :=
        ⟨c, Array.getElem_mem i.isLt, by
          simp [v, c, w.property, s.columns_eq, getElem!_pos, i.isLt]⟩
      return .yield ⟨t, fun r hr => .insert (.input src) rs.property eq r hr⟩)
  have loop (is : List (Fin s.terms.size)) (rs : R) (inv : I is rs.val) (z : FourierCache ctx) :
      ∃ t z', (forIn is rs next) z = .ok (t,z') ∧ I [] t.val := by
    induction is generalizing rs z with
    | nil => exact ⟨rs, z, rfl, inv⟩
    | cons i is ih =>
      rw [List.forIn_cons]
      by_cases hd : rs.val.size = dim
      · exact ⟨rs, z, by simp [next, hd, Bind.bind, StateT.bind, StateT.pure, Pure.pure,
            Except.bind, Except.pure], stop i is rs.val inv hd⟩
      obtain ⟨out, eq, good⟩ := step i is rs.val inv hd
      let v := differenceRow k p (columnReference ctx s.terms[i] last p) s.columns[i.val]!
      have src : DifferenceSource ctx k p last s.terms v :=
        ⟨_, Array.getElem_mem i.isLt, by simp [v, s.columns_eq, getElem!_pos, i.isLt]⟩
      let t : R := ⟨out, fun r hr => .insert (.input src) rs.property eq r hr⟩
      obtain ⟨z', hz⟩ := total s.terms[i] last p z
      have nr : next i rs z = .ok (.yield t, z') := by
        simp only [next, beq_iff_eq, hd, ↓reduceIte, Bind.bind, StateT.bind,
          hz, Except.bind]
        rw [onInsert_ok eq]
        rfl
      obtain ⟨result, final, run, doneInv⟩ := ih t good z'
      refine ⟨result, final, ?_, doneInv⟩
      change (next i rs z >>= _) = _
      rw [nr]
      exact run
  obtain ⟨out, z, run, good⟩ := loop _ known base cache
  exact ⟨out, z, by
    unfold cuspTargets
    change ((forIn ((List.finRange s.terms.size).drop start) known next) cache >>= fun pr =>
      .ok (pr.1,pr.2)) = _
    rw [run]; rfl, good⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
