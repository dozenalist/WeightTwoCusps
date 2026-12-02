module

public import Eisenstein.Tactic.Tables
public meta import Mathlib.Util.Qq
public meta import Lean.Elab.Tactic.Simproc
public meta import Lean.LabelAttribute

/-! # Reusing certified q-expansion prefixes -/

public section

open UpperHalfPlane

namespace WeightTwoCusps.Eisenstein.Tactic

/-- Retain a shorter table and expose just its missing coefficients. -/
theorem append_from_prefix {f : ℍ → ℂ} {m : ℕ} {xs : List ℂ}
    (h : first_coeffs m f = xs) (n : ℕ) (hm : m ≤ n) :
    first_coeffs n f = xs ++ (List.range (n - m)).map
      (fun j ↦ (qExpansion 1 f).coeff (m + j)) := by
  rw [← h]
  simp only [first_coeffs_eq_map_range]
  conv_lhs => rw [← Nat.add_sub_of_le hm, List.range_add, List.map_append, List.map_map]
  rfl

end WeightTwoCusps.Eisenstein.Tactic

public meta section

open Lean Meta Simp Qq

/-- Register a proved concrete `first_coeffs` table for `eisenstein_coeff`. -/
register_label_attr eisenstein_cache

namespace WeightTwoCusps.Eisenstein.Tactic

private structure Prefix where
  size : Nat
  length : Q(ℕ)
  values : Q(List ℂ)
  proof : Expr

private def consider (f : Expr) (n : Nat) (best : Option Prefix) (proof type : Expr) :
    MetaM (Option Prefix) := withNewMCtxDepth do
  let (params, _, type) ← forallMetaTelescope (← instantiateMVars type)
  let some (_, lhs, xs) := type.eq? | return best
  let_expr first_coeffs m g := lhs | return best
  unless ← withReducible (isDefEq f g) do return best
  let m ← instantiateMVars m
  let some size ← getNatValue? m | return best
  if size == 0 || xs.isAppOf ``first_coeffs then return best
  -- The shortest covering table minimizes truncation. Otherwise retain the longest prefix.
  if let some b := best then
    if (n ≤ b.size && (size < n || b.size ≤ size)) ||
        (b.size < n && size ≤ b.size) then return best
  -- A basis constant normally determines every parameter. Proof-irrelevance
  -- can leave a proof binder unassigned; fill it only from the local context.
  for param in params do
    unless ← param.mvarId!.isAssigned do
      let _ ← param.mvarId!.assumptionCore
  let proof ← instantiateMVars (mkAppN proof params)
  if proof.hasMVar then return best
  return some ⟨size, m, ← instantiateMVars xs, proof⟩

private def findPrefix (f : Expr) (n : Nat) : MetaM (Option Prefix) := do
  let mut best := none
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      best ← consider f n best decl.toExpr decl.type
      if best.any (·.size == n) then return best
  for name in ← labelled `eisenstein_cache do
    let proof ← mkConstWithFreshMVarLevels name
    best ← consider f n best proof (← inferType proof)
    if best.any (·.size == n) then return best
  return best

/-- Consult local and registered certificates before expanding a factor. -/
simproc_decl cachedPrefix (first_coeffs _ _) := fun e => do
  have e : Q(List ℂ) := e
  let ~q(first_coeffs $n $f) := e | return .continue
  let some size ← getNatValue? (← whnf n) | return .continue
  let some p ← findPrefix f size | return .continue
  if p.size == size then return .visit {expr := p.values, proof? := some p.proof}
  have m : Q(ℕ) := p.length
  have xs : Q(List ℂ) := p.values
  have h : Q(first_coeffs $m $f = $xs) := p.proof
  if size < p.size then
    let hm ← mkDecideProofQ q($n ≤ $m)
    return .visit {expr := q(List.take $n $xs), proof? := some q(prefix_of_prefix $h $n $hm)}
  let hm ← mkDecideProofQ q($m ≤ $n)
  let proof := q(append_from_prefix $h $n $hm)
  return .visit {expr := (← inferType proof).appArg!, proof? := some proof}

/-- A table for the entire product can answer a single degree directly. -/
simproc_decl cachedCoefficient ((qExpansion 1 _).coeff _) := fun e => do
  have e : Q(ℂ) := e
  let ~q((qExpansion 1 $f).coeff $n) := e | return .continue
  let some degree ← getNatValue? (← whnf n) | return .continue
  let some p ← findPrefix f (degree + 1) | return .continue
  unless degree < p.size do return .continue
  have m : Q(ℕ) := p.length
  have xs : Q(List ℂ) := p.values
  have h : Q(first_coeffs $m $f = $xs) := p.proof
  let hn ← mkDecideProofQ q($n < $m)
  let proof := q(coeff_of_prefix $h $n $hn)
  return .visit {expr := (← inferType proof).appArg!, proof? := some proof}

end WeightTwoCusps.Eisenstein.Tactic
