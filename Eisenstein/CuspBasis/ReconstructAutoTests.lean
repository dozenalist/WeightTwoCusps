module

import Eisenstein.CuspBasis.ReconstructAuto

/-! End-to-end reconstruction through the native basis producer. -/

noncomputable section

open WeightTwoCusps

namespace WeightTwoCusps.Eisenstein.ReconstructionTests

@[cusp_form_simps] private def automaticTripleDelta :
    cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0, 3]

example : first_coeffs 2 automaticTripleDelta.val = [0, 3] := by simp

-- The ordinary full-level declaration keeps the row symbolic until reconstruction reads it.
@[cusp_basis_simps] private def selectedTwelve :
    Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1)) := by
  cusp_basis

@[cusp_form_simps] private def fromSelectedTwelve :
    cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0, 7] using selectedTwelve

example : first_coeffs 2 fromSelectedTwelve.val = [0, 7] := fromSelectedTwelve_first_coeffs

@[cusp_form_simps] private def automaticZero :
    cuspFormsWithCharacter 4 (1 : DirichletCharacter ℂ 1) :=
  cusp_form_from_coeffs [0]

example : first_coeffs 1 automaticZero.val = [0] := by simp

example : True := by
  fail_if_success cusp_form_from_coeffs [0] (membership := assumption)
  trivial

end WeightTwoCusps.Eisenstein.ReconstructionTests
