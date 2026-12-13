module

public import Eisenstein.CuspBasis.SelectedLevelOne
public meta import Eisenstein.CuspBasis.SelectedLevelOne
public meta import Eisenstein.CuspBasis.Search

/-! Checked literal windows and native display of the selected Fourier rows. -/

namespace WeightTwoCusps.Eisenstein.CuspBasis

/-- Keep the concrete search parameters on an independently proved polynomial
window so that a later coefficient query can propose the literal to check. -/
@[expose] public noncomputable def productWindow (_N _k _a _j m : ℕ) [NeZero m]
    (rows : List Poly) : List ℂ := rows.map (cyclotomicValue m)

public theorem productWindow_entry (N k a j m : ℕ) [NeZero m] (rows : List Poly)
    (n : ℕ) (h : n < (productWindow N k a j m rows).length) (v : Poly)
    (hv : rows[n]! = v) : (productWindow N k a j m rows)[n] = cyclotomicValue m v := by
  have hn : n < rows.length := by simpa [productWindow] using h
  rw [getElem!_pos rows n hn] at hv
  exact (List.getElem_map ..).trans (congrArg (cyclotomicValue m) hv)

end WeightTwoCusps.Eisenstein.CuspBasis

public meta section
open Lean Meta
namespace WeightTwoCusps.Eisenstein.CuspBasis

/-- Certified equalities identifying a symbolic selected window with its literal
row. A consumer can share the same checked evaluation across declarations. -/
register_label_attr cusp_basis_window

private def registeredWindow? (e : Expr) : MetaM (Option Simp.Result) := do
  let check (h : Expr) : MetaM (Option Simp.Result) := do
    let (args, _, type) ← forallMetaTelescope (← inferType h)
    let some (_, lhs, rhs) := type.eq? | return none
    unless lhs.isAppOf ``Search.selectedPrefix && (← withReducible (isDefEq lhs e)) do return none
    let proof ← instantiateMVars (mkAppN h args)
    if proof.hasExprMVar then return none
    return some { expr := ← instantiateMVars rhs, proof? := some proof }
  for h in ← getLCtx do
    if let some result ← check h.toExpr then return some result
  for name in ← labelled `cusp_basis_window do
    if let some result ← check (← mkConstWithFreshMVarLevels name) then return some result
  return none

/-- Resolve a registered window or use the full-level window evaluator. -/
def checkedSelectedWindow? (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOf ``Search.selectedPrefix do return none
  if let some window ← registeredWindow? e then return some window
  literalSelectedPrefix? e

/-- Check a requested single coefficient against the independent certified
series. The native answer is only a hint to the kernel equality check. -/
def literalProductEntry? (e : Expr) : MetaM (Option Simp.Result) := do
  let_expr GetElem.getElem _ _ _ _ _ xs index bound := e | return none
  let_expr productWindow level wt label pos m _ rows := xs | return none
  let some N ← getNatValue? level | return none
  let some k ← getNatValue? wt | return none
  let some a ← getNatValue? label | return none
  let some j ← getNatValue? pos | return none
  let some n ← getNatValue? index | return none
  let .ok (_, ys) := Search.basisWithExpansion N k a (some n) false true | return none
  let some row := ys[j]? | return none
  let some poly := row[n]? | return none
  let v := toExpr poly
  let entry ← mkAppM ``getElem! #[rows, index]
  let hv ← mkAuxTheorem (← mkEq entry v) (← mkEqRefl v)
  let proof ← mkAppM ``productWindow_entry #[level, wt, label, pos, m, rows, index, bound, v, hv]
  return some { expr := (← inferType proof).appArg!, proof? := some proof }

/-- Share a selected expansion among the rows printed by a single command. -/
abbrev DisplayRowsCache := IO.Ref (Option (Expr × Nat × Nat × Array Search.Column))

/-- Read the requested coefficients directly in the search's power basis. -/
def selectedDisplayRow? (e : Expr) (count : Nat) (cache? : Option DisplayRowsCache := none) :
    MetaM (Option (Nat × Search.Column)) := do
  let_expr Search.selectedPrefix N k a last mode prefer j := e | return none
  let some N ← getNatValue? N | return none
  let some k ← getNatValue? k | return none
  let some a ← getNatValue? a | return none
  let some j ← getNatValue? (← whnf j) | return none
  let last ← if last.isAppOf ``Option.none then pure none else do
    let_expr Option.some _ n := last | return none
    let some degree ← getNatValue? n | return none
    pure (some (min degree (count - 1)))
  let readFlag (b : Expr) : Option Bool :=
    if b.isConstOf ``Bool.true then some true
    else if b.isConstOf ``Bool.false then some false else none
  let some mode := readFlag mode | return none
  let some prefer := readFlag prefer | return none
  let key := e.appFn!
  let cached ← match cache? with
    | some cache => cache.get
    | none => pure none
  let hit := cached.bind fun (prev, size, order, rows) =>
    if prev == key && size == count then some (order, rows) else none
  let some (order, rows) ← (do
    if let some result := hit then return some result
    let .ok (b, rows) := Search.basisWithExpansion N k a last mode prefer | return none
    if let some cache := cache? then cache.set (some (key, count, b.fieldOrder, rows))
    return some (b.fieldOrder, rows)) | return none
  let some row := rows[j]? | return none
  return some (order, row.extract 0 count)

end WeightTwoCusps.Eisenstein.CuspBasis
