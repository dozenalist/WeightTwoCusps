module

public import Eisenstein.CuspBasis.Search.LevelSevenColumns
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.SieveWindow
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.CuspBasis.Search.Convolution
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.CyclotomicPrefix
import all Eisenstein.CuspBasis.ProductData
import all Eisenstein.Tactic.ProductCoefficient
import all Init.Data.Nat.Fold
meta import Eisenstein.CuspBasis.Search.LevelSevenColumns
meta import Lean.Elab.Tactic

/-! The three weight-two factors used with nonzero coordinates by the cubic
level-seven form, prepared for integer convolution through degree 99. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour

def preparedFactors : Array (List IntegerChannel) :=
  let u := levelOneCharacter
  let t := levelSevenTables[1]!
  let f := levelSevenTables[3]!
  #[prepareFactor (factorFromCharacters 6 p1.factors.left 99 u u),
    prepareFactor (factorFromCharacters 6 p1.factors.right 99 u t),
    prepareFactor (factorFromCharacters 6 p5.factors.left 99 u f)]

open Lean Meta Elab Tactic in
/-- Save the channel numerators and denominators once. The equality below
checks all entries against the divisor sums and the corrected weight-two series. -/
noncomputable def savedFactors : Array (List IntegerChannel) := by
  run_tac
    let rows ← preparedFactors.toList.mapM fun xs =>
      mkListLit (mkConst ``IntegerChannel) <| xs.map fun x =>
        mkApp2 (mkConst ``IntegerChannel.mk) (toExpr x.numerators) (toExpr x.denominator)
    let rowType := mkApp (mkConst ``List [.zero]) (mkConst ``IntegerChannel)
    (← getMainGoal).assign (← mkArrayLit rowType rows)

set_option maxHeartbeats 6000000 in
-- The kernel compares all three stored channels with the divisor sums through degree 99.
set_option maxRecDepth 32768 in
open Lean Meta Elab Tactic in
theorem preparedFactors_eq_saved : preparedFactors = savedFactors := by
  run_tac (← getMainGoal).assign (← mkEqRefl (mkConst ``savedFactors))

end WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour
