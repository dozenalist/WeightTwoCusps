module

import Eisenstein.CuspBasis
import WeightTwoCusps.Tactic.Basis
meta import Lean.Util.CollectAxioms

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane Module
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.CuspBasis.Tests

noncomputable section

-- The same syntax still solves eta basis obligations when imported after the product tactic.
example : Module.finrank ℂ (gamma0CuspForms 11) = 1 := by cusp_basis

abbrev AtLevel (N : ℕ) (k : ℤ) := cuspFormsWithCharacter k (1 : DirichletCharacter ℂ N)

@[cusp_basis_simps] def empty : Basis (Fin 0) ℂ (AtLevel 2 3) := by
  cusp_basis +upper_triangular +integral

/-- info: A basis of upper triangular forms for the space S_3(2, 1) -/
#guard_msgs in
#print_cusp_basis empty

example : HasIncreasingPivots (fun i ↦ ((empty i).val : ℍ → ℂ)) Fin.elim0 := by
  cusp_basis_property empty

example (i : Fin 0) : HasIntegralExpansion ((empty i).val : ℍ → ℂ) := by
  cusp_basis_property empty

@[cusp_basis_simps] def weightTwelve : Basis (Fin 1) ℂ (AtLevel 1 12) := by
  cusp_basis +upper_triangular

/--
info: A basis of upper triangular forms for the space S_12(1, 1)
  weightTwelve 0 = [0, 1, -24, 252]
-/
#guard_msgs in
#print_cusp_basis weightTwelve 4

/-- error: requested 101 coefficients, but only 100 are cached per form -/
#guard_msgs in
#print_cusp_basis weightTwelve 101

example : (qExpansion 1 ((weightTwelve 0).val : ℍ → ℂ)).coeff 2 = -24 := by
  eisenstein_coeff using weightTwelve_0_first_coeffs

-- Keep this declaration at the ordinary heartbeat limit, including all three 100-term rows.
@[cusp_basis_simps] def weightForty : Basis (Fin 3) ℂ (CuspForm 𝒮ℒ 40) := by cusp_basis

private theorem weightFortySelection :
    Search.CorrectSelection 1 40 1 (1 : DirichletCharacter ℂ 1) false true ∧
      finrank ℂ (AtLevel 1 40) = 3 :=
  ⟨Search.correctSelection (by decide) (Search.isConrey_levelOne _) false true,
    (finrank_character_level_one _ _ (by decide)).trans (by decide)⟩

-- The standalone declaration retains the executable's sparse expressions in order.
example : Search.basis 1 40 1 false true = .ok (Search.selectedData 1 40 1 false true) ∧
    ∃ h : (Search.selectedData 1 40 1 false true).coordinates.size = 3,
    ∀ j : Fin 3, (weightForty j : ℍ → ℂ) =
      (Search.selectedData 1 40 1 false true).form
        (Search.factorCharacters 1 1) ((finCongr h).symm j) := by
  have sel := weightFortySelection
  refine ⟨Search.basis_eq_ok (by decide) (by decide) (by decide) (by decide) false true,
    sel.1.indexSize sel.2, fun j => ?_⟩
  exact (coe_mappedFullBasis 40 (Search.basisOfSelection sel.1 sel.2) j).trans
    (Search.basisOfSelection_apply sel.1 sel.2 j)

-- The declaration itself has the selected row, at any requested precision.
example (j : Fin 3) (last : ℕ) :
    first_coeffs (last + 1) (weightForty j : ℍ → ℂ) =
      Search.selectedPrefix 1 40 1 (some last) false true j := by
  have sel := weightFortySelection
  exact (congrArg (first_coeffs (last + 1))
    (coe_mappedFullBasis 40 (Search.basisOfSelection sel.1 sel.2) j)).trans
    (Search.basisOfSelection_prefix sel.1 sel.2 j last)

-- No dimension, execution, or finite spanning premise, even with all inputs symbolic.
example {N k a : ℕ} [NeZero N] (hk : 3 ≤ k) (ha : 0 < a) (bound : a ≤ N)
    (cop : a.Coprime N) (mode prefer : Bool) (last : Option ℕ) :
    let out := (Search.selectedData N k a mode prefer, Search.selectedRows N k a last mode prefer)
    Search.basisWithExpansion N k a last mode prefer = .ok out ∧
      Search.ExpansionCorrect N k a last out :=
  Search.basisWithExpansion_eq_ok hk ha bound cop last mode prefer

example {N k a : ℕ} [NeZero N] (hk : 3 ≤ k) (ha : 0 < a) (bound : a ≤ N)
    (cop : a.Coprime N) (mode prefer : Bool) :
    (Search.selectedData N k a mode prefer).IsBasis k (Search.targetCharacter N a)
      (Search.factorCharacters N a) :=
  Search.basis_ok hk ha bound cop mode prefer

/--
info: A basis of forms for the space S_40(1, 1)
  weightForty 0 = [0, 1, 0, 0]
  weightForty 1 = [0, 0, 1, 0]
  weightForty 2 = [0, 0, 0, 1]
-/
#guard_msgs in
#print_cusp_basis weightForty 4

example : (qExpansion 1 (weightForty 2 : ℍ → ℂ)).coeff 3 = 1 := by
  eisenstein_coeff using weightForty_2_first_coeffs

example : (qExpansion 1 (weightForty 0 : ℍ → ℂ)).coeff 99 =
    302762410670905351962979020391577193984 := by
  eisenstein_coeff using weightForty_0_first_coeffs

example : (qExpansion 1 (weightForty 1 : ℍ → ℂ)).coeff 99 = 903947381490427637561070551433216 := by
  eisenstein_coeff using weightForty_1_first_coeffs

private theorem weightForty_coeff_99 :
    (qExpansion 1 (weightForty 2 : ℍ → ℂ)).coeff 99 = -313135568256793875454271677113 := by
  eisenstein_coeff using weightForty_2_first_coeffs

-- Compare the displayed pivots and the last cached coefficient with the executable.
#guard (Search.certifiedBasisWithExpansion 1 40 1 (some 99) false true).toOption.any fun out =>
  let rows := out.val.2
  rows.map (·.size) == #[100, 100, 100] &&
  rows.map (·.extract 0 4) == #[#[[], [1], [], []], #[[], [], [1], []], #[[], [], [], [1]]] &&
  rows.map (·[99]!) == #[[302762410670905351962979020391577193984],
    [903947381490427637561070551433216], [-313135568256793875454271677113]]

-- At full level every candidate has conductor one. The general catalogue and
-- its single-character specialization must therefore choose the same sparse data.
#guard match Search.basis 1 40 1 false false, Search.basis 1 40 1 false true with
  | .ok a, .ok b => a.products == b.products && a.coordinates == b.coordinates &&
      a.pivotRows == b.pivotRows
  | _, _ => false

#print axioms weightForty
#print axioms weightForty_2_first_coeffs
#print axioms weightForty_coeff_99
#print axioms Search.basis_ok
#print axioms Search.basisWithExpansion_eq_ok
#print axioms Search.correctSelection
#print axioms Search.selectedData_prefix
#print axioms Search.certifiedBasisWithExpansion_data
#print axioms Search.selectedCuspForms_spec
#print axioms range_splitHeckeDifference

-- Check the theorem, the program, and a declaration generated by the tactic.
run_cmd
  for decl in [``Search.borisovGunnells_newform_toric, ``Search.basis_eq_ok,
      ``Search.basis_ok, ``Search.basisWithExpansion_eq_ok, ``Search.exists_correctSelection,
      ``weightForty, ``weightForty_2_first_coeffs, ``weightForty_coeff_99] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on the unexpected axiom {ax}"

@[cusp_form_simps] def twiceDelta : AtLevel 1 12 := by
  cusp_form_from_coeffs [0, 2] using weightTwelve

example : first_coeffs 2 (twiceDelta.val : ℍ → ℂ) = [0, 2] := twiceDelta_first_coeffs

def weightTwentyFour : Basis (Fin 2) ℂ (AtLevel 1 24) := by
  cusp_basis +integral +upper_triangular

-- The products and coefficient rows may stay abstract when a run has already been proved.
@[cusp_basis_simps] def fromRun {N k a : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {b : Search.BasisData} {rows : Array Search.Column} (hχ : Search.IsConrey a χ)
    (run : Search.basisWithExpansion N k a (some 99) false true = .ok (b, rows))
    (size : b.coordinates.size = 1) : Basis (Fin 1) ℂ (cuspFormsWithCharacter k χ) := by
  cusp_basis

example {N k a : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {b : Search.BasisData} {rows : Array Search.Column} (hχ : Search.IsConrey a χ)
    (run : Search.basisWithExpansion N k a (some 99) false true = .ok (b, rows))
    (size : b.coordinates.size = 1) :
    first_coeffs 100 ((fromRun hχ run size 0).val : ℍ → ℂ) =
      rows[0]!.toList.map (Search.coefficientValue b.fieldOrder) :=
  fromRun_0_first_coeffs hχ run size

-- The theorem and generated row work before any numeric instance is specified.
@[cusp_basis_simps] def fromValidInput {N k a : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hk : 3 ≤ k) (hχ : Search.IsConrey a χ)
    (dim : finrank ℂ (cuspFormsWithCharacter k χ) = 1) :
    Basis (Fin 1) ℂ (cuspFormsWithCharacter k χ) := by cusp_basis

example {N k a : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hk : 3 ≤ k) (hχ : Search.IsConrey a χ)
    (dim : finrank ℂ (cuspFormsWithCharacter k χ) = 1) :
    first_coeffs 100 ((fromValidInput hk hχ dim 0).val : ℍ → ℂ) =
      Search.selectedPrefix N k a (some 99) false true 0 :=
  fromValidInput_0_first_coeffs hk hχ dim

-- A family selection theorem works at symbolic level and weight, before any
-- concrete expansion window is requested.
@[cusp_basis_simps] def fromSelection {N k a : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (selection : Search.CorrectSelection N k a χ false true)
    (dim : finrank ℂ (cuspFormsWithCharacter (k : ℤ) χ) = 1) :
    Basis (Fin 1) ℂ (cuspFormsWithCharacter k χ) := by cusp_basis

example {N k a : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (selection : Search.CorrectSelection N k a χ false true)
    (dim : finrank ℂ (cuspFormsWithCharacter (k : ℤ) χ) = 1) :
    first_coeffs 100 ((fromSelection selection dim 0).val : ℍ → ℂ) =
      Search.selectedPrefix N k a (some 99) false true 0 :=
  fromSelection_0_first_coeffs selection dim

example (i : Fin 2) : HasIntegralExpansion ((weightTwentyFour i).val : ℍ → ℂ) := by
  cusp_basis_property weightTwentyFour

example : HasIncreasingPivots (fun i ↦ ((weightTwentyFour i).val : ℍ → ℂ)) ![1, 2] := by
  cusp_basis_property weightTwentyFour

@[cusp_basis_simps] def levelTwo : Basis (Fin 1) ℂ (CuspForm (CongruenceSubgroup.Gamma0 2) 8) := by
  cusp_basis +integer +upper_triangular

/--
info: A basis of upper triangular forms for the space S_8(2, 1)
  levelTwo 0 = [0, 12096]
-/
#guard_msgs in
#print_cusp_basis levelTwo

example : (qExpansion 1 ((levelTwo 0) : ℍ → ℂ)).coeff 0 = 0 := by
  eisenstein_coeff using levelTwo_0_first_coeffs

example (i : Fin 1) : HasIntegralExpansion (levelTwo i : ℍ → ℂ) := by
  cusp_basis_property levelTwo

example : HasIncreasingPivots (fun i ↦ (levelTwo i : ℍ → ℂ)) ![1] := by
  cusp_basis_property levelTwo

open CongruenceSubgroup in
@[cusp_basis_simps] def levelTwoTwelve : Basis (Fin 2) ℂ (CuspForm (Gamma0 2) 12) := by cusp_basis

/--
info: A basis of forms for the space S_12(2, 1)
  levelTwoTwelve 0 = []
  levelTwoTwelve 1 = []
-/
#guard_msgs in
#print_cusp_basis levelTwoTwelve 0

example : (qExpansion 1 (levelTwoTwelve 0 : ℍ → ℂ)).coeff 1 = 1 := by
  eisenstein_coeff using levelTwoTwelve_0_first_coeffs

@[cusp_basis_simps] def fullLevel : Basis (Fin 1) ℂ (CuspForm (SL(2, Z)) 12) := by
  cusp_basis +integral +upper_triangular

example : Basis (Fin 1) ℂ (CuspForm (SL(2, ℤ)) 12) := fullLevel

example : (qExpansion 1 (fullLevel 0 : ℍ → ℂ)).coeff 2 = -41472 := by
  eisenstein_coeff using fullLevel_0_first_coeffs

example (i : Fin 1) : HasIntegralExpansion (fullLevel i : ℍ → ℂ) := by
  cusp_basis_property fullLevel

example : HasIncreasingPivots (fun i ↦ (fullLevel i : ℍ → ℂ)) ![1] := by
  cusp_basis_property fullLevel

-- The three columns use rational combinations of corrected weight-two factors.
example : Basis (Fin 3) ℂ (AtLevel 16 4) := by
  cusp_basis +upper_triangular

example {V : Type} [AddCommGroup V] [Module ℂ V] (e : AtLevel 1 12 ≃ₗ[ℂ] V) :
    Basis (Fin 1) ℂ V := by
  cusp_basis via e

example : True := by
  fail_if_success
    have : Basis (Fin 2) ℂ (AtLevel 1 12) := by cusp_basis
  trivial

#print axioms weightTwelve_0_first_coeffs
#print axioms weightTwentyFour
#print axioms twiceDelta_first_coeffs

end
end WeightTwoCusps.Eisenstein.CuspBasis.Tests
