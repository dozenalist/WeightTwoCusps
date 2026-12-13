module

public import Eisenstein.CuspBasis.Tactic
public import Eisenstein.CuspBasis.SelectedWindow
public import Eisenstein.CuspBasis.Search.LevelSevenSelection
public import Eisenstein.CuspBasis.Search.LevelSevenHundred
import all Eisenstein.CuspBasis.Search.LevelSevenHundred
meta import Eisenstein.CuspBasis.Search.LevelSevenFactors
meta import Lean.Elab.Tactic

namespace WeightTwoCusps.Eisenstein.CuspBasis

attribute [cusp_basis_selection] Search.SevenFour.correctSelection

namespace Search.SevenFour

/-- Prepare the two nonzero product columns once. Each subsequent coefficient
lookup extracts digits of the packed integer products. -/
@[expose] public def convolutionPlans (fs : Array (List IntegerChannel)) :
    ProductPlan × ProductPlan :=
  ((prepareProduct (.ofOrder 6) fs[0]! fs[1]! 100).val,
    (prepareProduct (.ofOrder 6) fs[2]! fs[2]! 100).val)

open Lean Meta Lean.Elab.Tactic in
@[expose] public noncomputable def savedPlans : ProductPlan × ProductPlan := by
  run_tac
    let channel (x : IntegerChannel) := mkApp2 (mkConst ``IntegerChannel.mk)
      (toExpr x.numerators) (toExpr x.denominator)
    let quote (p : ProductPlan) := do
      let .packed rs := p | throwError "expected packed convolution"
      let rows ← rs.mapM fun row => mkListLit (mkConst ``PackedChannel) <| row.map fun x =>
        mkAppN (mkConst ``PackedChannel.mk) #[toExpr x.length, toExpr x.bits, toExpr x.base,
          toExpr x.digits, toExpr x.bias, toExpr x.denominator, channel x.left, channel x.right]
      let rows ← mkListLit (mkApp (mkConst ``List [.zero]) (mkConst ``PackedChannel)) rows
      pure (mkApp (mkConst ``ProductPlan.packed) rows)
    let (left, right) := convolutionPlans preparedFactors
    (← getMainGoal).assign (← mkAppM ``Prod.mk #[← quote left, ← quote right])

open Lean Meta Lean.Elab.Tactic in
private theorem plans_eq : convolutionPlans savedFactors = savedPlans := by
  run_tac (← getMainGoal).assign (← mkEqRefl (mkConst ``savedPlans))

@[expose] public def packedHundred (p : ProductPlan × ProductPlan) : List Poly :=
  let column (c : ProductColumn) (plan : ProductPlan) :=
    (heckeWindow c 99 1 (plan.read (.ofOrder 6))).toList
  (sumListRow (.ofOrder 6) [column p1 p.1, [], column p5 p.2]
    100 [(1,[4]),(3,[-8,3])]).take 100

private theorem packedHundred_eq : packedHundred savedPlans = hundredPolynomials savedFactors := by
  rw [← plans_eq]
  simp only [packedHundred, convolutionPlans, hundredPolynomials, productCoefficient_eq,
    (prepareProduct _ _ _ _).property]

end Search.SevenFour

/-- Use the prechecked packed products for the attribute's window and the
degree-specific divisor sums for every other requested precision. -/
@[cusp_basis_window] public theorem Search.SevenFour.certifiedWindow
    (allowTranslates preferCertifiable : Bool) (degree : ℕ) :
    selectedPrefix 7 4 2 (some degree) allowTranslates preferCertifiable 0 =
      productWindow 7 4 2 0 6 (if degree = 99 then packedHundred savedPlans
        else polynomials degree) := by
  by_cases h : degree = 99
  · subst degree
    simpa only [ite_true, packedHundred_eq] using
      selectedPrefix_eq_hundred (run allowTranslates preferCertifiable)
  · simpa only [h, ↓reduceIte] using
      selectedPrefix_window allowTranslates preferCertifiable degree

end WeightTwoCusps.Eisenstein.CuspBasis
