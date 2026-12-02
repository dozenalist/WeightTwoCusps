module

import Eisenstein.CuspBasis.Reconstruction
import Eisenstein.Weights.«12».Levels.«1».Characters.«1».Basis.Basis

/-! Contract tests for Sturm reconstruction, including a nonmonic triangular system. -/

noncomputable section

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane

namespace WeightTwoCusps.Eisenstein.ReconstructionTests

private abbrev deltaBasis := Weight12.Level1.Char1.basis

-- Compute a missing short prefix from the product expression.
example : cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0, -2] using Weight12.Level1.Char1.basis

@[eisenstein_cache] private theorem deltaPrefix :
    first_coeffs 2 ((deltaBasis 0).val : ℍ → ℂ) = [0, 1] := by
  rw [show deltaBasis 0 = levelOneDelta by
    simp only [deltaBasis, Weight12.Level1.Char1.basis, characterCuspBasis_apply]]
  change [(qExpansion 1 levelOneDelta.val).coeff 0, (qExpansion 1 levelOneDelta.val).coeff 1] = _
  rw [show (qExpansion 1 levelOneDelta.val).coeff 0 = 0 from LevelOne.delta_coeffs.1,
    levelOneDelta_coeff_one]

@[cusp_form_simps] private def tripleDelta :
    cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0, 3] using deltaBasis

example : first_coeffs 2 tripleDelta.val = [0, 3] := by simp

example : tripleDelta = (3 : ℂ) • deltaBasis 0 := by
  change (∑ i : Fin 1, (![3] : Fin 1 → ℂ) i • deltaBasis i) = _
  simp

@[cusp_form_simps] private def scaledDelta (c : ℂ) :
    cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0, c] using deltaBasis

example (c : ℂ) : first_coeffs 2 (scaledDelta c).val = [0, c] := by simp

example (b : Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1)))
    (_h : first_coeffs 2 (b 0).val = [0, Complex.I]) (x : ℂ) :
    cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0, x] using b

example (b : Module.Basis (Fin 2) ℂ (cuspFormsWithCharacter 24 (1 : DirichletCharacter ℂ 1)))
    (h₀ : first_coeffs 4 (b 0).val = [0, 2, 3, 19])
    (h₁ : first_coeffs 4 (b 1).val = [0, 0, -3, 5]) :
    cuspFormsWithCharacter 24 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0, 4, 12] using b

example (b : Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter 24 (1 : DirichletCharacter ℂ 1)))
    (_h : first_coeffs 3 (b 0).val = [0, 2, 3]) :
    cuspFormsWithCharacter 24 (1 : DirichletCharacter ℂ 1) := by
  fail_if_success cusp_form_from_coeffs [0, 4, 5] using b
  fail_if_success cusp_form_from_coeffs [1, 4, 6] using b
  fail_if_success cusp_form_from_coeffs [0, 4] using b
  exact 0

example (b : Module.Basis (Fin 0) ℂ (cuspFormsWithCharacter 4 (1 : DirichletCharacter ℂ 1))) :
    cuspFormsWithCharacter 4 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0] using b

section

variable (b : Module.Basis (Fin 3) ℂ (cuspFormsWithCharacter 72 (1 : DirichletCharacter ℂ 1)))

-- The last row is outside the three pivots. It must also pass the rational list check.
example (_h₀ : first_coeffs 7 (b 0).val = [0, 1/2, 1, 2/3, 0, 0, 2])
    (_h₁ : first_coeffs 7 (b 1).val = [0, 0, -2, 1/2, 3/2, 1, 0])
    (_h₂ : first_coeffs 7 (b 2).val = [0, 0, 0, 3, 1, 2, 1]) :
    cuspFormsWithCharacter 72 (1 : DirichletCharacter ℂ 1) := by
  fail_if_success cusp_form_from_coeffs [0, -1, -5, 5/12, 31/12, 13/6, -10/3] using b
  cusp_form_from_coeffs [0, -1, -5, 5/12, 31/12, 13/6, -11/3] using b

-- The same table size still supports complex parameters in the target.
example (x : ℂ) (_h₀ : first_coeffs 7 (b 0).val = [0, 1, 0, 0, 2, 0, 1])
    (_h₁ : first_coeffs 7 (b 1).val = [0, 0, 1, 0, 0, 0, 0])
    (_h₂ : first_coeffs 7 (b 2).val = [0, 0, 0, 1, 0, 0, 0]) :
    cuspFormsWithCharacter 72 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0, x, 0, 0, 2*x, 0, x] using b

end

end WeightTwoCusps.Eisenstein.ReconstructionTests
