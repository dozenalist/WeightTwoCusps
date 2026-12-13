module

import Eisenstein.CuspBasis
public meta import Eisenstein.CuspBasis.Search
public meta import Lean.Elab.Command

/-! # Timings for the total selector and the declarations it justifies

Run `lake env lean -j1 benchmarks/cusp-basis/total-search.lean` to check every case.
For a fresh process per measurement, set `CUSP_BASIS_SPACE` to `40`, `72`, or `level4`
and `CUSP_BASIS_BENCH` to `search`, `expansion`, `bare`, or `rows`. The `rows` case
also checks a generated prefix against the program, prints the axiom dependencies, and
times the degree-99 literal separately at weight 40. All timings exclude imports.
-/

set_option Elab.async false
-- Commands for other cases remain unelaborated in a single-case run.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Lean Elab Command WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane Module
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.CuspBasis.TotalSearchBench

private meta def enabled (space mode : String) : CommandElabM Bool := do
  let s := (← IO.getEnv "CUSP_BASIS_SPACE").getD "all"
  let m := (← IO.getEnv "CUSP_BASIS_BENCH").getD "all"
  unless ["all", "40", "72", "level4"].contains s do
    throwError "unknown benchmark space {s}"
  unless ["all", "search", "expansion", "bare", "rows"].contains m do
    throwError "unknown benchmark operation {m}"
  return (s == "all" || s == space) && (m == "all" || m == mode)

elab "#total_search " space:str level:num weight:num dimension:num : command => do
  let tag := space.getString
  let N := level.getNat
  let k := weight.getNat
  let d := dimension.getNat
  if ← enabled tag "search" then
    let t ← IO.monoNanosNow
    let b ← ofExcept (Search.basis N k 1 false true)
    let elapsed := (← IO.monoNanosNow) - t
    unless b.coordinates.size == d && b.pivotRows.size == d do
      throwError "unexpected basis size for {tag}"
    logInfo m!"{tag} search {elapsed} ns"
  if ← enabled tag "expansion" then
    let t ← IO.monoNanosNow
    let (b, rows) ← ofExcept (Search.basisWithExpansion N k 1 (some 99) false true)
    let elapsed := (← IO.monoNanosNow) - t
    unless b.coordinates.size == d && b.pivotRows.size == d && rows.size == d &&
        rows.all (·.size == 100) do
      throwError "unexpected expansion shape for {tag}"
    for row in rows, pivot in b.pivotRows do
      unless pivot < 100 && row[0]! == [] && row[pivot]! == [1] do
        throwError "unexpected pivot for {tag}"
    if k == 40 then
      unless rows.map (·.extract 0 4) ==
          #[#[[], [1], [], []], #[[], [], [1], []], #[[], [], [], [1]]] &&
          rows.back![99]! == [-313135568256793875454271677113] do
        throwError "unexpected weight-40 coefficients"
    logInfo m!"{tag} expansion {elapsed} ns"

elab "#total_case " space:str operation:str " in " c:command : command => do
  let tag := space.getString
  let op := operation.getString
  let mode := if op == "check" || op == "coefficient" then "rows" else op
  unless ← enabled tag mode do return
  let t ← IO.monoNanosNow
  elabCommand c
  let elapsed := (← IO.monoNanosNow) - t
  unless op == "check" do logInfo m!"{tag} {op} {elapsed} ns"

#total_search "40" 1 40 3

#total_case "40" "bare" in
noncomputable def bare40 : Basis (Fin 3) ℂ (CuspForm 𝒮ℒ 40) := by cusp_basis

#total_case "40" "rows" in
@[cusp_basis_simps] noncomputable def rows40 : Basis (Fin 3) ℂ (CuspForm 𝒮ℒ 40) := by
  cusp_basis

#total_case "40" "check" in
example : first_coeffs 100 (rows40 2 : ℍ → ℂ) =
    Search.selectedPrefix 1 40 1 (some 99) false true 2 := rows40_2_first_coeffs

#total_case "40" "check" in
/--
info: A basis of forms for the space S_40(1, 1)
  rows40 0 = [0, 1, 0, 0]
  rows40 1 = [0, 0, 1, 0]
  rows40 2 = [0, 0, 0, 1]
-/
#guard_msgs in
#print_cusp_basis rows40 4

#total_case "40" "coefficient" in
private theorem coeff99 :
    (qExpansion 1 (rows40 2 : ℍ → ℂ)).coeff 99 = -313135568256793875454271677113 := by
  eisenstein_coeff using rows40_2_first_coeffs

#total_case "40" "check" in
#print axioms rows40

#total_case "40" "check" in
#print axioms rows40_2_first_coeffs

#total_case "40" "check" in
#print axioms coeff99

-- A weight beyond the previous finite coverage proof.
#total_search "72" 1 72 6

#total_case "72" "bare" in
noncomputable def bare72 : Basis (Fin 6) ℂ (CuspForm 𝒮ℒ 72) := by cusp_basis

#total_case "72" "rows" in
@[cusp_basis_simps] noncomputable def rows72 : Basis (Fin 6) ℂ (CuspForm 𝒮ℒ 72) := by
  cusp_basis

#total_case "72" "check" in
example : first_coeffs 100 (rows72 5 : ℍ → ℂ) =
    Search.selectedPrefix 1 72 1 (some 99) false true 5 := rows72_5_first_coeffs

#total_case "72" "check" in
#print axioms rows72_5_first_coeffs

-- Exercise the principal character at a composite modulus.
#total_search "level4" 4 6 1

#total_case "level4" "bare" in
noncomputable def bareLevel4 : Basis (Fin 1) ℂ
    (cuspFormsWithCharacter 6 (1 : DirichletCharacter ℂ 4)) := by cusp_basis

#total_case "level4" "rows" in
@[cusp_basis_simps] noncomputable def rowsLevel4 : Basis (Fin 1) ℂ
    (cuspFormsWithCharacter 6 (1 : DirichletCharacter ℂ 4)) := by cusp_basis

#total_case "level4" "check" in
example : first_coeffs 100 ((rowsLevel4 0).val : ℍ → ℂ) =
    Search.selectedPrefix 4 6 1 (some 99) false true 0 := rowsLevel4_0_first_coeffs

#total_case "level4" "check" in
#print axioms rowsLevel4_0_first_coeffs

end WeightTwoCusps.Eisenstein.CuspBasis.TotalSearchBench
