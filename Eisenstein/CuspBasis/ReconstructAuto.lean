module

public import Eisenstein.CuspBasis.Tactic
public import Eisenstein.CuspBasis.Reconstruction

/-! # Reconstruct a character cusp form without naming its basis

`cusp_form_from_coeffs [0, 3]` reads the character, level, and weight from the goal.
The same native search supplies the dimension and product data. The generated echelon
basis and the Sturm prefix are checked before the form is returned.
-/

public meta section

open Lean Meta Elab Tactic
open WeightTwoCusps.Eisenstein.CuspBasis

namespace WeightTwoCusps.Eisenstein.Tactic

syntax (name := autoCuspFormFromCoeffs) "cusp_form_from_coeffs " term:arg
  (atomic("(" "conrey" ":=") num ")")? (atomic("(" "membership" ":=") tacticSeq ")")? : tactic

elab_rules : tactic
  | `(tactic| cusp_form_from_coeffs $xs:term $[(conrey := $label:num)]?
      $[(membership := $mem:tacticSeq)]?) => withMainContext do
    let space ← getMainTarget
    let s ← requestForSpace space none true false (label.map (·.getNat))
    let data := s.data
    let idx := mkApp (mkConst ``Fin) (toExpr data.dimension)
    let basisType ← mkAppOptM ``Module.Basis #[idx, mkConst ``Complex, space, none, none, none]
    let basis ← mkFreshExprSyntheticOpaqueMVar basisType
    let goals ← getGoals
    try
      setGoals [basis.mvarId!]
      try Term.withoutErrToSorry <| withoutRecover <| do
        if data.dimension == 0 then
          evalTactic (← `(tactic| exact basisOfFinrankZero (by first
            | assumption | eisenstein_dimension
            | (apply Nat.eq_zero_of_le_zero; $(← s.atCharacter (← dimensionTac))))))
        else
          generate s true false mem
      catch err =>
        throwError "could not certify the generated triangular basis\n{err.toMessageData}"
      if let g :: _ ← getUnsolvedGoals then
        throwError "unresolved triangular basis obligation\n{← g.getType}"
    finally
      setGoals goals
    let b ← Term.exprToSyntax (← instantiateMVars basis)
    try Term.withoutErrToSorry <| withoutRecover <|
      evalTactic (← `(tactic| cusp_form_from_coeffs $xs using $b))
    catch err => throwError "could not reconstruct from the generated basis\n{err.toMessageData}"

/-- Term notation uses the expected character cusp space to select its triangular basis. -/
syntax "cusp_form_from_coeffs " term:arg (" using " term:arg)? : term

macro_rules
  | `(cusp_form_from_coeffs $xs:term using $b:term) =>
    `(by cusp_form_from_coeffs $xs using $b)
  | `(cusp_form_from_coeffs $xs:term) => `(by cusp_form_from_coeffs $xs)

end WeightTwoCusps.Eisenstein.Tactic
