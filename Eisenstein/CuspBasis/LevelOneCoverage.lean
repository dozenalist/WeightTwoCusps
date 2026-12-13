module

public import Eisenstein.CuspBasis.LevelOneCertificate
public meta import Eisenstein.CuspBasis.LevelOneCertificate

/-! Checked outputs of the full-level selector through weight 64. -/

open Lean Meta Elab Tactic
namespace WeightTwoCusps.Eisenstein.CuspBasis

@[expose] public def levelOneCoverageLimit : ℕ := 64

set_option maxHeartbeats 0 in
-- Build the whole finite table once. Each inserted column has a kernel proof.
set_option maxRecDepth 4096 in
-- The proof-only readers contain nested verified lookups.
/-- The ordinary and Hecke candidate windows through Sturm for each weight.
These checked inputs serve later requests for literal coefficients. -/
@[expose] public noncomputable def sturmReaders : Array Search.LevelOneReader := by
  run_tac
    let reads ← liftMetaM <| (List.range (levelOneCoverageLimit + 1)).mapM levelOneSturmReader
    (← getMainGoal).assign (← mkArrayLit (mkConst ``Search.LevelOneReader) reads)

@[expose] public noncomputable def readSturm (k : ℕ) : Search.LevelOneReader :=
  sturmReaders[k]?.getD (Search.levelOneColumnFor k)

private meta def exactOutputName (k : ℕ) : Name :=
  Name.str `WeightTwoCusps.Eisenstein.CuspBasis.FullLevelOutputs s!"weight{k}"

-- Keep the ordered sparse result of the Sturm computation for coefficient queries.
-- Each theorem has the literal BasisData in its type. Reading it at a later precision
-- requires no reduction of the Gaussian elimination or the search.
set_option maxHeartbeats 0 in
-- Check the sparse output at every positive-dimensional weight in the cache.
set_option maxRecDepth 4096 in
run_cmd
  Command.liftTermElabM do
    for k in [:levelOneCoverageLimit + 1] do
      let d := CharacterDimension.levelOneCuspDim k
      if d == 0 then continue
      let read := mkApp (mkConst ``readSturm) (toExpr k)
      let b ← levelOneCertificate k d (some read)
      let #[_, _, _, run, _] := b.getAppArgs
        | throwError "expected a full-level selector certificate"
      addDecl <| .thmDecl {
        name := exactOutputName k
        levelParams := []
        type := ← inferType run
        value := run }

/-- Use the saved, kernel-checked sparse record for a positive-dimensional covered weight. -/
public meta def levelOneExactBasis (k d : ℕ) : MetaM Expr := do
  let run := mkConst (exactOutputName k)
  mkAppM ``Search.levelOneSelectedBasis #[run, ← mkEqRefl (toExpr d)]

end WeightTwoCusps.Eisenstein.CuspBasis
