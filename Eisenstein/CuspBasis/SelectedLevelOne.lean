module

public import Eisenstein.CuspBasis.LevelOneCoverage
public import Eisenstein.CuspBasis.Search.Selected
public meta import Eisenstein.CuspBasis.LevelOneCoverage
import all Eisenstein.CuspBasis.Search.LevelOneOutput
import all Eisenstein.CuspBasis.Search.RowWindow
meta import all Eisenstein.CuspBasis.LevelOneCertificate
meta import Lean.Elab.Tactic

/-! Full-level specializations of the ordered search and its Fourier prefix. -/

@[expose] public noncomputable section
open Module UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

theorem levelOneForm_prefix {k d : ℕ} {b : Search.BasisData}
    (run : Search.basis 1 k 1 false true = .ok b) (size : b.coordinates.size = d)
    (j : Fin d) (degree : ℕ) :
    first_coeffs (degree + 1) (b.form (Search.factorCharacters 1 1) ((finCongr size).symm j)) =
      Search.selectedPrefix 1 k 1 (some degree) false true j :=
  Search.form_prefix_of_basis run (some degree) _

/-- Connect a checked rational window to the symbolic row without reducing the public selector. -/
theorem levelOnePrefix_eq_rats {k d degree : ℕ} {b : Search.BasisData} {qs : Array (List ℚ)}
    (run : Search.basis 1 k 1 false true = .ok b) (size : b.coordinates.size = d)
    (rows : ∀ j : Fin d, first_coeffs (degree + 1)
      (b.form (Search.factorCharacters 1 1) ((finCongr size).symm j)) = qs[j.val]!.map Rat.cast)
    (j : Fin d) :
    Search.selectedPrefix 1 k 1 (some degree) false true j = qs[j.val]!.map Rat.cast :=
  (levelOneForm_prefix run size j degree).symm.trans (rows j)

open Lean Meta in
/-- Build the readers used for literal full-level entries through degree 99. -/
public meta def levelOneProductReaders : MetaM Expr := do
  let mut readers := #[]
  for k in [:levelOneCoverageLimit + 1] do
    let fallback := mkApp (mkConst ``Search.levelOneColumnWith) (mkConst ``Search.sharedBernoulli)
    if CharacterDimension.levelOneCuspDim k == 0 then
      readers := readers.push fallback
    else
      let b ← ofExcept (Search.basis 1 k 1 false true)
      let products := b.products.filter fun c => c.prime == 1 &&
        c.factors.left.weight > 2 && c.factors.right.weight > 2
      let (read, _) ← checkedColumns { b with products } [(99, 1)]
      readers := readers.push read
  mkArrayLit (mkConst ``Search.LevelOneReader) readers.toList

set_option maxHeartbeats 0 in
-- Build the product columns once for the same weight family as the saved sparse selections.
set_option maxRecDepth 4096 in
open Lean Meta Lean.Elab.Tactic in
/-- Each reader contains proved product columns through degree 99. The sparse
coordinates and the resulting basis coefficients are evaluated by the consumer. -/
def fullLevelProductReaders : Array Search.LevelOneReader := by
  run_tac (← getMainGoal).assign (← levelOneProductReaders)

def fullLevelProductReader (k : ℕ) : Search.LevelOneReader :=
  fullLevelProductReaders[k]?.getD (Search.levelOneColumnWith Search.sharedBernoulli)

open Search in
/-- The row of the selected data as a sparse sum over verified product columns. -/
private theorem selectedHundred_eq {k d : ℕ} {b : BasisData}
    (hk : 2 ≤ k) (hd : d ≠ 0) (dim : CharacterDimension.levelOneCuspDim k = d)
    (run : basis 1 k 1 false true = .ok b) (j : Fin b.coordinates.size) :
    selectedPrefix 1 k 1 (some 99) false true j =
      ((sumListRow (.ofOrder 1) (listWindows (fullLevelProductReader k) b 99) 100
        b.coordinates[j].toList).take 100).map (coefficientValue b.fieldOrder) := by
  have hr := levelOne_expansion (degree := 99) hk hd dim (fullLevelProductReader k) run
  rw [selectedPrefix, selectedRows, selectedData, hr, run]
  change ((expandedLevelOne (fullLevelProductReader k) b 99)[j.val]!).toList.map _ = _
  simp [expandedLevelOne_eq_lists, sumListRows, getElem!_pos, j.isLt, Except.toOption]

open Search in
private theorem mappedEntry {m n : ℕ} {xs : List ℂ} {ps : List Poly} {v : Poly}
    (e : xs = ps.map (coefficientValue m)) (hn : n < xs.length) (hv : ps[n]! = v) :
    xs[n] = coefficientValue m v := by
  subst xs
  have h : n < ps.length := by simpa using hn
  rw [getElem!_pos ps n h] at hv
  simp [hv]

end WeightTwoCusps.Eisenstein.CuspBasis
end

public meta section
open Lean Meta
namespace WeightTwoCusps.Eisenstein.CuspBasis

/-- Cache a checked window for all rows, so reading a second vector shares the selection,
convolutions and sparse sums. The key fixes the flags, level and precision by construction. -/
private initialize checkedFullLevelRows : EnvExtension (Std.HashMap ℕ (Expr × Array Expr)) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- For an indexed lookup, check just the requested entry in its sparse row. -/
def literalLevelOneEntry? (e : Expr) : MetaM (Option Simp.Result) := do
  let_expr GetElem.getElem _ _ _ _ _ xs n bound := e | return none
  let_expr Search.selectedPrefix lev wt lab last mode prefer pos := xs | return none
  unless (← getNatValue? lev) == some 1 && (← getNatValue? lab) == some 1 &&
      mode.isConstOf ``Bool.false && prefer.isConstOf ``Bool.true do return none
  let_expr Option.some _ last := last | return none
  unless (← getNatValue? last) == some 99 do return none
  let some k ← getNatValue? wt | return none
  let some j ← getNatValue? (← whnf pos) | return none
  let some degree ← getNatValue? (← whnf n) | return none
  let d := CharacterDimension.levelOneCuspDim k
  unless k ≤ levelOneCoverageLimit && degree < 100 do return none
  let some index := (if h : j < d then some (toExpr (⟨j, h⟩ : Fin d)) else none) | return none
  let basis ← levelOneExactBasis k d
  let #[_, _, data, run, _] := basis.getAppArgs | return none
  let dim := toExpr d
  let hk ← mkDecideProof (← mkAppM ``LE.le #[toExpr 2, wt])
  let hd ← mkDecideProof (← mkAppM ``Ne #[dim, toExpr 0])
  let size ← mkDecideProof (← mkEq (mkApp (mkConst ``CharacterDimension.levelOneCuspDim) wt) dim)
  let eq := mkAppN (mkConst ``selectedHundred_eq) #[wt, dim, data, hk, hd, size, run, index]
  let rhs := (← inferType eq).appArg!
  let .ok (_, rows) := Search.basisWithExpansion 1 k 1 (some degree) false true | return none
  let some row := rows[j]? | return none
  let some poly := row[degree]? | return none
  let value := toExpr poly
  let entry ← mkAppM ``getElem! #[rhs.appArg!, n]
  let hv ← withOptions (Lean.Elab.async.set · false) <|
    mkAuxTheorem (← mkEq entry value) (← mkEqRefl value)
  let proof ← mkAppM ``mappedEntry #[eq, bound, hv]
  let literal ← if let [q] := poly then
    mkAppOptM ``Rat.cast
      #[some (mkConst ``Complex), none, some (Mathlib.Meta.NormNum.mkRawRatLit q)]
    else pure (← inferType proof).appArg!
  return some { expr := literal, proof? := some proof }

/-- Materialize a concrete selected row when a consumer needs its entries. -/
def literalSelectedPrefix? (e : Expr) : MetaM (Option Simp.Result) := do
  let_expr Search.selectedPrefix n k a last mode prefer j := e | return none
  unless (← getNatValue? n) == some 1 && (← getNatValue? a) == some 1 &&
      mode.isConstOf ``Bool.false && prefer.isConstOf ``Bool.true do return none
  let_expr Option.some _ degree := last | return none
  unless (← getNatValue? degree) == some 99 do return none
  let some k ← getNatValue? k | return none
  let some j ← getNatValue? (← whnf j) | return none
  let d := CharacterDimension.levelOneCuspDim k
  if h : j < d then
    let (rows, literals) ← match (checkedFullLevelRows.getState (← getEnv))[k]? with
      | some cached => pure cached
      | none => do
        let b ← if k ≤ levelOneCoverageLimit then levelOneExactBasis k d
          else levelOneCertificate k d
        let (prefixes, literals) ← levelOnePrefixes b k d
        let #[weight, count, data, run, size] := b.getAppArgs | failure
        let proof ← withTransparency .all <| mkAppOptM ``levelOnePrefix_eq_rats
          #[weight, count, some (toExpr 99), data, none, run, size, prefixes]
        let entry := (← mkAuxTheorem (← inferType proof) proof, literals)
        modifyEnv (checkedFullLevelRows.modifyState · (·.insert k entry))
        pure entry
    let pf := mkApp rows (toExpr (⟨j, h⟩ : Fin d))
    let rhs := (← inferType pf).appArg!
    return some { expr := mkApp rhs.appFn! literals[j]!, proof? := some pf }
  return none

end WeightTwoCusps.Eisenstein.CuspBasis
