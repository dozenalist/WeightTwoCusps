module

public import Eisenstein.Tactic.Product
public meta import Eisenstein.Tactic.Product
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Util.Qq
public meta import Lean.Elab.Tactic.Simproc

/-! # Checked arithmetic for products of two Eisenstein coefficient tables -/

public meta section

open Lean Meta Simp Qq Mathlib.Meta.NormNum
open WeightTwoCusps.EtaQuotient

namespace WeightTwoCusps.Eisenstein.Tactic

private structure RationalEntry where
  term : Q(ℂ)
  value : Rat
  isRat : Expr
  deriving Inhabited

private def readEntry (term : Q(ℂ)) : MetaM RationalEntry := do
  let ⟨value, _, _, proof⟩ ← deriveRat term q(inferInstanceAs (DivisionRing ℂ))
  return ⟨term, value, proof⟩

private def readTable (xs : Q(List ℂ)) : MetaM (Array RationalEntry) := do
  let mut entries := #[]
  let mut tail := xs
  repeat
    let reduced ← withTransparency .default (whnf tail)
    match_expr reduced with
    | List.nil _ => return entries
    | List.cons _ x rest =>
      entries := entries.push (← readEntry x)
      tail := rest
    | _ => failure
  return entries

private def denominator (entries : Array RationalEntry) : Nat :=
  entries.foldl (fun d x ↦ d.lcm x.value.den) 1

private def scaledValues (entries : Array RationalEntry) (d : Nat) : Array Int :=
  entries.map fun x ↦ x.value.num * (d / x.value.den : Nat)

/-- Assemble the entry proofs without simplifying a long equality of complex lists. -/
private def tableProof (entries : Array RationalEntry) (d : Q(ℕ)) (values : Array Int) :
    MetaM Expr := do
  let mut xs := q(([] : List ℂ))
  let mut zs := q(([] : List ℤ))
  let mut proof ← mkEqRefl xs
  for i in [:entries.size] do
    let j := entries.size - 1 - i
    let e := entries[j]!
    have x : Q(ℂ) := e.term
    have z : Q(ℤ) := toExpr values[j]!
    let hx := mkAppN (mkConst ``eq_unpack_of_isRat) #[x, d, z, e.isRat]
    proof := mkAppN (mkConst ``cons_unpack) #[x, d, z, xs, zs, hx, proof]
    xs := mkApp3 (mkConst ``List.cons [.zero]) q(ℂ) x xs
    zs := mkApp3 (mkConst ``List.cons [.zero]) q(ℤ) z zs
  return proof

private def complexLiteral (v : Rat) : MetaM Q(ℂ) := do
  let n : Q(ℂ) ← mkNumeral q(ℂ) v.num.natAbs
  let magnitude : Q(ℂ) ← if v.den == 1 then pure n else do
    let d : Q(ℂ) ← mkNumeral q(ℂ) v.den
    pure q($n / $d)
  return if v < 0 then q(-$magnitude) else magnitude

/-- Balanced base digits recover signed coefficients. Twice the product of the
one-norms bounds every digit away from the carry threshold. -/
private def packedPrefix (xs ys : Array Int) (len : Nat) : Array Int := Id.run do
  let norm (a : Array Int) : Nat := a.foldl (fun v x ↦ v + x.natAbs) 0
  let bound : Nat := norm xs * norm ys
  if bound == 0 then return Array.replicate len 0
  let base : Int := 2 * (bound : Int) + 1
  let pack (a : Array Int) := a.foldr (fun z tail ↦ z + base * tail) 0
  let mut product := pack xs * pack ys
  let mut out := Array.emptyWithCapacity len
  for _ in [:len] do
    let residue := product % base
    let digit := if residue > (bound : Int) then residue - base else residue
    out := out.push digit
    product := (product - digit) / base
  return out

private def diagonal (xs ys : Array Int) (n : Nat) : Int := Id.run do
  let mut total := 0
  for i in [(n + 1 - ys.size):min xs.size (n + 1)] do
    total := total + xs[i]! * ys[n - i]!
  return total

private def checkedTrue (p : Q(Bool)) : MetaM Expr := do
  -- Seal the closed arithmetic proof so subsequent rewrites can reuse it.
  let name ← withOptions (Lean.Elab.async.set · false) <|
    mkAuxLemma [] q($p = true) q(Eq.refl true)
  return mkConst name

private def rationalProduct (s len : Nat) (left right : Array RationalEntry) (square : Bool) :
    MetaM Simp.Result := do
  let a := denominator left
  let b := denominator right
  let ai := scaledValues left a
  let bi := scaledValues right b
  let packed := s == 0 && len > 1
  let ci := if packed then packedPrefix ai bi len else
    (Array.range len).map fun j ↦ diagonal ai bi (s + j)
  let output ← ci.mapM fun z ↦ do readEntry (← complexLiteral (mkRat z (a * b)))
  have da : Q(ℕ) := toExpr a
  have db : Q(ℕ) := toExpr b
  have ta : Q(List ℤ) := toExpr ai.toList
  have tb : Q(List ℤ) := toExpr bi.toList
  have tc : Q(List ℤ) := toExpr ci.toList
  have start : Q(ℕ) := toExpr s
  have count : Q(ℕ) := toExpr len
  let ha ← mkDecideProofQ q($da ≠ 0)
  let hb ← mkDecideProofQ q($db ≠ 0)
  let lengthProof ← mkEqRefl count
  let core ← if packed then do
    let check ← checkedTrue q(packedProductCheck $count $ta $tb $tc)
    let cert := mkAppN (mkConst ``packedProductCheck_sound) #[count, ta, tb, tc, check]
    pure <| mkAppN (mkConst ``productWindow_packed) #[count, da, db, ta, tb, tc, ha, hb,
      lengthProof, cert]
  else do
    let check ← checkedTrue q(diagonalCheck $start $count $ta $tb $tc)
    pure <| mkAppN (mkConst ``productWindow_checked) #[start, count, da, db, ta, tb, tc,
      ha, hb, lengthProof, check]
  let hx ← tableProof left da ai
  let hy ← if square then pure hx else tableProof right db bi
  let hz ← tableProof output q($da * $db) ci
  let lhs ← mkCongr (← mkCongrArg q(productWindow $start $count) hx) hy
  let proof ← mkEqTrans lhs (← mkEqTrans core (← mkEqSymm hz))
  return { expr := ← mkListLit q(ℂ) (output.toList.map (·.term)), proof? := some proof }

/-- A single diagonal or a packed prefix, after both factor lists have been normalized. -/
simproc_decl productWindow_numeric (productWindow _ _ _ _) := fun e => do
  have e : Q(List ℂ) := e
  let ~q(productWindow $s $len $xs $ys) := e | return .continue
  if xs.isAppOf ``first_coeffs || ys.isAppOf ``first_coeffs then return .continue
  let some s ← getNatValue? (← whnf s) | return .continue
  let some len ← getNatValue? (← whnf len) | return .continue
  let some left ← (observing? (readTable xs) : MetaM _) | return .continue
  let square := xs == ys
  let some right ← (if square then pure (some left) else observing? (readTable ys) : MetaM _)
    | return .continue
  return .done (← rationalProduct s len left right square)

end WeightTwoCusps.Eisenstein.Tactic
