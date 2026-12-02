module

public meta import Eisenstein.CuspBasis.Reconstruction

/-! # Display the certified coefficient rows of a named cusp basis -/

public meta section
open Lean Meta Elab Qq
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.Tactic

/-- The rational evaluator stores raw `mkRat` literals under a complex cast. -/
private def displayCoefficient (x : Q(ℂ)) : MetaM MessageData := do
  let ~q((($r : ℚ) : ℂ)) := x | return m!"{x}"
  let_expr mkRat z d := r | return m!"{x}"
  let some den := d.rawNatLit? | return m!"{x}"
  unless z.isAppOf ``Int.ofNat || z.isAppOf ``Int.negOfNat do return m!"{x}"
  let some n := z.appArg!.rawNatLit? | return m!"{x}"
  let num : Int := if z.isAppOf ``Int.ofNat then n else -(n : Int)
  return m!"{mkRat num den}"

private def printSpace (space : Expr) : TermElabM (Expr × Expr × MessageData) := do
  let level ← mkFreshExprMVar (mkConst ``Nat)
  let reduced ← whnfD space
  if reduced.isAppOf ``CuspForm then
    let group := reduced.appFn!.appArg!
    let gamma ← Term.elabTerm (← `(fun N : ℕ ↦
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)))) none
    if ← isDefEq group (gamma.beta #[level]) then
      return (reduced.appArg!, ← instantiateMVars level, "1")
    if ← isDefEq group (← Term.elabTerm (← `(𝒮ℒ)) none) then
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
    for j in [:generated.size / 2] do
      -- The attribute stores each entry lemma followed by its checked prefix lemma.
      let cert := mkAppN (mkConst generated[2*j+1]! (info.levelParams.map mkLevelParam)) params
      let some (_, lhs, rhs) := (← inferType cert).eq? | throwError "expected a prefix equality"
      let_expr first_coeffs size _ := lhs | throwError "expected a cached coefficient prefix"
      let some available ← getNatValue? size | throwError "expected a concrete prefix length"
      if length > available then
        throwError "requested {length} coefficients, but only {available} are cached per form"
      let values ← readList rhs length
      let row := MessageData.joinSep (← liftMetaM (values.toList.mapM displayCoefficient)) ", "
      msg := msg ++ m!"\n  {id} {j} = [{row}]"
    logInfo msg

end WeightTwoCusps.Eisenstein.Tactic
