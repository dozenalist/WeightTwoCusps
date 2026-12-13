module

public import Eisenstein.CuspBasis.Search.LevelSevenCandidates
public import Eisenstein.CuspBasis.Search.LevelSevenStage
public import Eisenstein.CuspBasis.Search.LevelSevenWindow
public import Eisenstein.CuspBasis.Search.SpanningBasis
import all Eisenstein.CuspBasis.Search.LevelSevenParameters
import all Eisenstein.CuspBasis.Search.LevelSevenWindow
import all Eisenstein.CuspBasis.Search

/-! The exact output of the ordinary first tier for the cubic character at level seven. -/

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour

private abbrev cs := Thunk.mk fun _ : Unit => levelSevenTables
private abbrev target := levelSevenTables[1]!
private abbrev fresh (p : ℕ) := candidates 7 4 2 6 6 p (by decide) levelSevenTables
  sevenPrimitiveCatalogue target #[(6, 0)]
private abbrev catSearch (p : ℕ) (mode : Bool) := searchCatalogueStage ctx
  (fun c d q => checkedFourierColumn ctx c d q) 4 p 2 1 (fresh p)
  (fun _ => singleCandidates 7 4 6 p sevenPrimitiveCatalogue target) false mode
  (fun _ h => h.translate) (some fun _ => exhaustivePairs 7 4 6 p sevenPrimitiveCatalogue target)
private def dataOf {d : ℕ} (out : Found 7 4 2 d 1 cs.get target) : BasisData :=
  ⟨7, 4, 2, d, out.order, out.products, out.coordinates, out.pivots⟩

set_option maxHeartbeats 1200000 in
-- Match the computed stage with the field-order loop for the full level-seven catalogue.
set_option maxRecDepth 8192 in
private theorem found (mode prefer : Bool)
    (hh : stageSelection (catSearch 29 mode) {} = some stageData)
    (pos : 0 < target.order) :
    ∃ out, findProducts 7 4 2 2 1 (by decide) mode prefer cs target pos = .ok out ∧
      dataOf out = data := by
  let p := Nat.find (Nat.exists_prime_gt_modEq_one (k := 7) 7 (by decide))
  have staged : stageSelection (catSearch p mode) {} = some stageData := by
    rw [show p = 29 from splitPrime_eq]
    exact hh
  cases e : (catSearch p mode).run {} with
  | error err =>
    change catSearch p mode {} = _ at e
    simp only [stageSelection, e] at staged; cases staged
  | ok pair =>
    obtain ⟨st, cache⟩ := pair
    cases st with
    | widen =>
      change catSearch p mode {} = _ at e
      simp only [stageSelection, e] at staged; cases staged
    | found s xs targets cert =>
      change catSearch p mode {} = _ at e
      simp only [stageSelection, e, stageData, Option.some.injEq, Prod.mk.injEq] at staged
      unfold findProducts
      simp only [show ¬(1 : Nat) = 0 by decide, show ¬(7 : Nat) = 1 by decide,
        false_and, dite_false]
      split
      next err h => cases h.symm.trans primitiveCatalogue_seven
      next cat h =>
        cases h.symm.trans primitiveCatalogue_seven
        simp only [bind, Except.bind, pure, Except.pure, fieldOrders_eq,
          List.forIn_cons, List.forIn_nil]
        have ord : fieldOrders cs.get target.order pos = (6, [⟨6, by decide, by decide⟩]) :=
          fieldOrders_eq _
        rw [ord]
        simp only [List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure,
          StateT.run, show ((2 : Nat) == 1) = false by decide, show ¬(4 : Nat) ≥ 6 by decide,
          decide_false, Bool.false_eq_true, ite_false, Bool.false_and, partition_false,
          Array.empty_append, ite_self, show ((6 : Nat) != 6) = false by decide]
        conv =>
          pattern searchCatalogueStage _ _ _ _ _ _ _ _ _ _ _ _ {}
          change catSearch p mode {}
          rw [e]
        refine ⟨_, rfl, ?_⟩
        change (BasisData.mk 7 4 2 2 6 s.terms xs (pivotDegrees 2 targets)) = data
        rw [staged.1, staged.2.1, staged.2.2]
        rfl

set_option maxHeartbeats 1200000 in
-- Specializing the basis search reduces the dimension and Sturm bound in the result type.
set_option maxRecDepth 8192 in
private theorem basis_of_first_stage (mode prefer : Bool)
    (hh : stageSelection (catSearch 29 mode) {} = some stageData) :
    basis 7 4 2 mode prefer = .ok data := by
  unfold basis searchBasis
  simp only [show ¬(7 : Nat) = 0 by decide, dite_false, show ¬(4 : Nat) < 2 by decide,
    show ((2 : Nat) == 0 || 2 > 7 || Nat.gcd 2 7 != 1) = false by decide,
    Bool.false_eq_true, ite_false]
  split
  next err h => cases h.symm.trans lookupTarget_seven_two
  next tables t h =>
    cases h.symm.trans lookupTarget_seven_two
    have foundAt (d : ℕ) (hd : d = 2) :
        ∃ out, findProducts 7 4 2 d 1 (by decide) mode prefer cs target
          (lookupTarget_laws lookupTarget_seven_two).2.1 = .ok out ∧ dataOf out = data := by
      subst d
      exact found mode prefer hh _
    obtain ⟨out, run, ho⟩ := foundAt _ sturm_eq
    dsimp only [cs, target] at run
    simp only [dimension_eq, bind, Except.bind, run, pure, Except.pure,
      Functor.map, Except.map, Except.ok.injEq]
    exact ho

set_option maxHeartbeats 1200000 in
-- Unify the eleven explicit product columns with the dependent first-stage certificate.
set_option maxRecDepth 8192 in
/-- Every translate and preference setting returns these three products, this sparse
coordinate row and this monic pivot, in the original encounter order. -/
public theorem run (allowTranslates preferCertifiable : Bool) :
    basis 7 4 2 allowTranslates preferCertifiable = .ok data :=
  basis_of_first_stage allowTranslates preferCertifiable
    (catalogueStage _ candidates_eq _ false allowTranslates _ _ {})

/-- The selected basis of the cubic character space at weight four, including every
Fourier prefix, without a hypothesis about the search or its output length. -/
public theorem correctSelection (allowTranslates preferCertifiable : Bool) :
    CorrectSelection 7 4 2 Conrey.Level7.Char2.character allowTranslates preferCertifiable :=
  correctSelection_of_isOk isConrey_seven_two
    (congrArg Except.isOk (run allowTranslates preferCertifiable))

/-- A literal evaluator for the sole row in the positive order-six embedding. -/
public theorem selectedPrefix_window (allowTranslates preferCertifiable : Bool) (degree : ℕ) :
    selectedPrefix 7 4 2 (some degree) allowTranslates preferCertifiable 0 =
      productWindow 7 4 2 0 6 (polynomials degree) :=
  selectedPrefix_eq_window (run allowTranslates preferCertifiable) degree

end WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour
