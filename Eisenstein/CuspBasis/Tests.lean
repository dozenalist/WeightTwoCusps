module

import Eisenstein.CuspBasis

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane Module
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.CuspBasis.Tests

noncomputable section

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

@[cusp_form_simps] def twiceDelta : AtLevel 1 12 := by
  cusp_form_from_coeffs [0, 2] using weightTwelve

example : first_coeffs 2 (twiceDelta.val : ℍ → ℂ) = [0, 2] := twiceDelta_first_coeffs

def weightTwentyFour : Basis (Fin 2) ℂ (AtLevel 1 24) := by
  cusp_basis +integral +upper_triangular

example (i : Fin 2) : HasIntegralExpansion ((weightTwentyFour i).val : ℍ → ℂ) := by
  cusp_basis_property weightTwentyFour

example : HasIncreasingPivots (fun i ↦ ((weightTwentyFour i).val : ℍ → ℂ)) ![1, 2] := by
  cusp_basis_property weightTwentyFour

@[cusp_basis_simps] def levelTwo : Basis (Fin 1) ℂ (CuspForm (CongruenceSubgroup.Gamma0 2) 8) := by
  cusp_basis +integral +upper_triangular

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

@[cusp_basis_simps] def fullLevel : Basis (Fin 1) ℂ (CuspForm (SL(2, Z)) 12) := by
  cusp_basis +integral +upper_triangular

example : Basis (Fin 1) ℂ (CuspForm (SL(2, ℤ)) 12) := fullLevel

example : (qExpansion 1 (fullLevel 0 : ℍ → ℂ)).coeff 2 = -41472 := by
  eisenstein_coeff using fullLevel_0_first_coeffs

example (i : Fin 1) : HasIntegralExpansion (fullLevel i : ℍ → ℂ) := by
  cusp_basis_property fullLevel

example : HasIncreasingPivots (fun i ↦ (fullLevel i : ℍ → ℂ)) ![1] := by
  cusp_basis_property fullLevel

-- The three GP columns use rational combinations of corrected weight-two factors.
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
