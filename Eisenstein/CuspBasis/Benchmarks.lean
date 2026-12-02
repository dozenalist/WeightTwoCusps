module

import Eisenstein.CuspBasis
import Eisenstein.Characters.«7»
import Eisenstein.Weights.«4».Levels.«5».Characters.«1».Basis.Forms
public meta import Lean.Elab.Command

/-! # Live benchmarks and coverage checks for `cusp_basis`

From the package root, run `lake lean Eisenstein/CuspBasis/Benchmarks.lean -- -j1`
with PARI/GP available.
Each labelled time covers one command after imports. The trace shows stages of that same
invocation. The cache and subsequent lookup are timed as separate commands.
-/

set_option Elab.async false
set_option linter.privateModule false

open Lean Elab Command
open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane Module
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.CuspBasis.Benchmarks

elab "#bench " label:str " in " cmd:command : command => do
  let start ← IO.monoMsNow
  elabCommand cmd
  logInfo m!"{label.getString}: {(← IO.monoMsNow) - start} ms"

noncomputable section

abbrev Principal (N : ℕ) (k : ℤ) := cuspFormsWithCharacter k (1 : DirichletCharacter ℂ N)

section
-- The trace output is part of this benchmark.
set_option linter.style.setOption false
set_option trace.cusp_basis.timing true

#bench "Empty by parity" in
def empty : Basis (Fin 0) ℂ (Principal 2 3) := by cusp_basis +upper_triangular +integral

-- All four combinations of flags on the same two-dimensional space.
#bench "Weight 24, plain" in
def plain : Basis (Fin 2) ℂ (Principal 1 24) := by cusp_basis

#bench "Weight 24, triangular" in
def triangular : Basis (Fin 2) ℂ (Principal 1 24) := by cusp_basis +upper_triangular

#bench "Weight 24, integral" in
def integral : Basis (Fin 2) ℂ (Principal 1 24) := by cusp_basis +integral

#bench "Weight 24, both" in
def both : Basis (Fin 2) ℂ (Principal 1 24) := by cusp_basis +upper_triangular +integral

#bench "Full modular group, Delta" in
def delta : Basis (Fin 1) ℂ (CuspForm (SL(2, ℤ)) 12) := by cusp_basis +upper_triangular

#bench "Gamma0 2, weight 8" in
def gammaZero : Basis (Fin 1) ℂ (CuspForm (CongruenceSubgroup.Gamma0 2) 8) := by cusp_basis

#bench "Transport along a linear equivalence" in
example {V : Type} [AddCommGroup V] [Module ℂ V] (e : Principal 1 12 ≃ₗ[ℂ] V) :
    Basis (Fin 1) ℂ V := by cusp_basis via e

#bench "Level 16, corrected weight-two factors" in
def corrected : Basis (Fin 3) ℂ (Principal 16 4) := by cusp_basis +upper_triangular

#bench "Level 8, weight-one factor" in
def weightThree : Basis (Fin 1) ℂ (cuspFormsWithCharacter 3 Conrey.Level8.Char3.character) := by
  cusp_basis +upper_triangular

#bench "Level 7, rejected cubic certificate" in
/-- Grid.unpackRows 4 -/
#guard_msgs (error, substring := true) in
example : Basis (Fin 1) ℂ (cuspFormsWithCharacter 4 Conrey.Level7.Char2.character) := by cusp_basis

#bench "Level 5, supplied cuspidality" in
example (f : Principal 5 4) (hf : (f.val : ℍ → ℂ) = Weight4.Level5.Char1.form1) :
    Basis (Fin 1) ℂ (Principal 5 4) := by
  cusp_basis (membership := exact ⟨f, hf⟩)

set_option maxHeartbeats 1600000 in
-- Certifying four integral columns needs the larger budget used by NonprincipalTests.
#bench "Level 8, quadratic character" in
def quadratic : Basis (Fin 4) ℂ (cuspFormsWithCharacter 6 Conrey.Level8.Char5.character) := by
  cusp_basis +upper_triangular +integral

#bench "Cache four 100-term rows" in
attribute [cusp_basis_simps] quadratic

#bench "Look up degree 99" in
example : (qExpansion 1 ((quadratic 0).val : ℍ → ℂ)).coeff 99 = -221184 := by
  eisenstein_coeff using quadratic_0_first_coeffs

#bench "Cache two 100-term rows" in
attribute [cusp_basis_simps] triangular

#bench "Reconstruct from the cached weight-24 basis" in
@[cusp_form_simps] def reconstructed : Principal 1 24 := by
  cusp_form_from_coeffs [0, 0, 1] using triangular

example : first_coeffs 3 (reconstructed.val : ℍ → ℂ) = [0, 0, 1] := reconstructed_first_coeffs

end

-- Pin the diagnostic as well as the failure so a missing GP installation or an
-- unrelated elaboration error cannot pass for a coverage limitation.
/-- error: cusp_basis: the product search requires weight at least two -/
#guard_msgs in
example (χ : DirichletCharacter ℂ 23) : Basis (Fin 1) ℂ (cuspFormsWithCharacter 1 χ) := by
  cusp_basis

/-- error: cusp_basis: expected a concrete dimension -/
#guard_msgs in
example (d : ℕ) : Basis (Fin d) ℂ (Principal 1 24) := by cusp_basis

/-- error: cusp_basis: expected a numeric level -/
#guard_msgs in
example (N : ℕ) : Basis (Fin 1) ℂ (Principal N 12) := by cusp_basis

/-- cusp_basis: expected a numeric weight -/
#guard_msgs (substring := true) in
example (k : ℤ) : Basis (Fin 1) ℂ (Principal 1 k) := by cusp_basis

/-- error: cusp_basis: specify (conrey := a) for this character -/
#guard_msgs in
example (χ : DirichletCharacter ℂ 7) : Basis (Fin 1) ℂ (cuspFormsWithCharacter 4 χ) := by
  cusp_basis

/-- cusp_basis: expected Gamma0 or the full modular group -/
#guard_msgs (substring := true) in
example : Basis (Fin 1) ℂ (CuspForm (CongruenceSubgroup.Gamma1 11) 2) := by cusp_basis

/-- error: cusp_basis: the goal has Fin 2, but PARI computed dimension 1 -/
#guard_msgs in
example : Basis (Fin 2) ℂ (Principal 1 12) := by cusp_basis

/-- same-level products represent 1 of 2 cusp dimensions -/
#guard_msgs (substring := true) in
example : Basis (Fin 2) ℂ (Principal 37 2) := by cusp_basis

-- Compare with the successful call above on exactly the same space and GP column.
example : True := by
  fail_if_success
    have : Basis (Fin 1) ℂ (Principal 5 4) := by cusp_basis
  trivial

/-- +integral needs integer-valued factor characters -/
#guard_msgs (substring := true) in
example : Basis (Fin 1) ℂ (cuspFormsWithCharacter 4 Conrey.Level7.Char2.character) := by
  cusp_basis +integral

end
end WeightTwoCusps.Eisenstein.CuspBasis.Benchmarks
