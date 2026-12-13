module

public meta import Eisenstein.CuspBasis.Reconstruction

/-! # Display the certified coefficient rows of a named cusp basis -/

public meta section
open Lean Meta Elab Qq
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.Tactic

private def displayRat (q : Expr) : MetaM Rat := do
  let some n ← getIntValue? (← whnf (← mkAppM ``Rat.num #[q])) | failure
  let some d ← getNatValue? (← whnf (← mkAppM ``Rat.den #[q])) | failure
  return mkRat n d

/-- Show rational coordinates in the same ascending power basis as the selector. -/
private def displayCoefficient (x : Q(ℂ)) : MetaM MessageData := do
  if x.isAppOf ``cyclotomicValue then
    let some coeffs ← getListLitOf? x.appArg! (fun q => observing? (displayRat q))
      | return m!"{x}"
    let m := x.getAppArgs[0]!
    match coeffs.toList with
    | [] => return "0"
    | [q] => return m!"{q}"
    | qs => return m!"cyclotomicValue {m} [{MessageData.joinSep (qs.map fun q => m!"{q}") ", "}]"
  let ~q((($r : ℚ) : ℂ)) := x | return m!"{x}"
  let_expr mkRat z d := r | return m!"{x}"
  let some den := d.rawNatLit? | return m!"{x}"
  unless z.isAppOf ``Int.ofNat || z.isAppOf ``Int.negOfNat do return m!"{x}"
  let some n := z.appArg!.rawNatLit? | return m!"{x}"
  let num : Int := if z.isAppOf ``Int.ofNat then n else -(n : Int)
  return m!"{mkRat num den}"

private def displayPolynomials (order : MessageData) (ps : List (List Rat)) : MessageData :=
  MessageData.joinSep (ps.map fun
    | [] => m!"0"
    | [q] => m!"{q}"
    | qs => m!"cyclotomicValue {order} [{MessageData.joinSep (qs.map fun q => m!"{q}") ", "}]") ", "

/-- Evaluate the executable data in a certified row once for display. Some
parameterized or noncomputable tables need the ordinary expression reader. -/
private def displayWindow? (rhs : Expr) (length : Nat) : MetaM (Option MessageData) := do
  if rhs.isAppOfArity ``rationalWindow 4 then
    let rows := rhs.getAppArgs[2]!
    if rows.hasFVar || rows.hasMVar then return none
    let some qs ← observing? (unsafe Meta.evalExpr (List ℚ) q(List ℚ) rows) | return none
    return some (MessageData.joinSep ((qs.take length).map fun q => m!"{q}") ", ")
  let_expr CuspBasis.productWindow _ _ _ _ m _ rows := rhs | return none
  if rows.hasFVar || rows.hasMVar then return none
  let some ps ← observing? (unsafe Meta.evalExpr (List (List ℚ)) q(List (List ℚ)) rows)
    | return none
  return some (displayPolynomials m!"{m}" (ps.take length))

private def printSpace (space : Expr) : TermElabM (Expr × Expr × MessageData) := do
  let level ← mkFreshExprMVar (mkConst ``Nat)
  let reduced ← whnfD space
  if reduced.isAppOf ``CuspForm then
    let group := reduced.appFn!.appArg!
    let gamma ← Term.elabTerm (← `(fun N : ℕ ↦
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)))) none
    if ← isDefEq group (gamma.beta #[level]) then
      return (reduced.appArg!, ← instantiateMVars level, "1")
    if ← isDefEq group q(𝒮ℒ) then
      return (reduced.appArg!, toExpr 1, "1")
    throwError "expected Gamma0 or the full modular group, found {group}"
  let weight ← mkFreshExprMVar (mkConst ``Int)
  let character ← mkFreshExprMVar (← mkAppM ``DirichletCharacter #[mkConst ``Complex, level])
  let submodule ← mkAppM ``cuspFormsWithCharacter #[weight, character]
  let carrier ← mkAppM ``Subtype #[← mkAppM ``SetLike.coe #[submodule]]
  unless ← isDefEq space carrier do throwError "expected a character cusp space, found {space}"
  return (← instantiateMVars weight, ← instantiateMVars level, m!"{← instantiateMVars character}")

/-- Print the first `n` cached coefficients (starting at degree zero) of each basis form.
Omitting `n` uses the character Sturm bound as the number of coefficients. -/
elab "#print_cusp_basis " id:ident count:(num)? : command => Command.liftTermElabM do
  let src ← realizeGlobalConstNoOverloadWithInfo id
  let some generated := cuspBasisSimpsAttribute.getParam? (← getEnv) src
    | throwErrorAt id "expected a declaration tagged @[cusp_basis_simps]"
  let info ← getConstInfo src
  forallTelescopeReducing info.type fun params type => do
    let (weight, level, character) ← printSpace type.getAppArgs[2]!
    let length ← match count with
      | some n => pure n.getNat
      | none => do
        let some k ← getNatValue? (← whnfD (← mkAppM ``Int.toNat #[weight]))
          | throwError "specify a coefficient count for symbolic weight {weight}"
        let some N ← getNatValue? (← whnfD level)
          | throwError "specify a coefficient count for symbolic level {level}"
        -- The Gamma0 index is N times ∏_{p | N} (1 + 1/p).
        let index := N.primeFactorsList.eraseDups.foldl (fun a p ↦ a / p * (p + 1)) N
        pure (k * index / 12)
    let upper := upperCuspBases.isTagged (← getEnv) src
    let forms := if upper then "upper triangular forms" else "forms"
    let mut msg := m!"A basis of {forms} for the space S_{weight}({level}, {character})"
    let cache : CuspBasis.DisplayRowsCache ← IO.mkRef none
    for j in [:generated.size / 2] do
      -- The attribute stores each entry lemma followed by its checked prefix lemma.
      let cert := mkAppN (mkConst generated[2*j+1]! (info.levelParams.map mkLevelParam)) params
      let some (_, lhs, rhs) := (← inferType cert).eq? | throwError "expected a prefix equality"
      let_expr first_coeffs size _ := lhs | throwError "expected a cached coefficient prefix"
      let some available ← getNatValue? size | throwError "expected a concrete prefix length"
      if length > available then
        throwError "requested {length} coefficients, but only {available} are cached per form"
      let row ← if length == 0 then pure m!""
      else if let some (m, ps) ← CuspBasis.selectedDisplayRow? rhs length cache then
        pure (displayPolynomials m!"{m}" ps.toList)
      else if let some row ← displayWindow? rhs length then
        pure row
      else do
        let values ← if rhs.isAppOf ``CuspBasis.productWindow then
          (Array.range length).mapM fun index => do
            let i := toExpr index
            let hi ← mkDecideProof (← mkAppM ``LT.lt #[i, size])
            let proof ← mkAppM ``coeff_of_prefix #[cert, i, hi]
            let entry := (← inferType proof).appArg!
            let some lit ← CuspBasis.literalProductEntry? entry | return entry
            return lit.expr
        else readList rhs length
        pure (MessageData.joinSep (← liftMetaM (values.toList.mapM displayCoefficient)) ", ")
      msg := msg ++ m!"\n  {id} {j} = [{row}]"
    logInfo msg

end WeightTwoCusps.Eisenstein.Tactic
