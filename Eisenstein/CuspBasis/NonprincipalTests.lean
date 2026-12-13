module

import Eisenstein.Characters.«7»
import Eisenstein.CuspBasis

/-! On-demand bases and certified Fourier coefficients for quadratic and cubic characters. -/

set_option linter.privateModule false

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane Module
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.CuspBasis.Tests

noncomputable abbrev evenQuadraticEight := CharacterKernel.characterOfExponents
  (exponentTableHom 8 2 [0,0,0,1,0,1,0,0] (by decide +kernel) (by decide +kernel))

-- This declaration checks four product combinations and certifies 100 coefficients of each.
set_option maxHeartbeats 1600000 in
@[cusp_basis_simps] noncomputable def evenQuadraticBasis :
    Basis (Fin 4) ℂ (cuspFormsWithCharacter 6 evenQuadraticEight) := by
  cusp_basis +upper_triangular +integral (conrey := 5)

example : (qExpansion 1 ((evenQuadraticBasis 0).val : ℍ → ℂ)).coeff 99 = -221184 := by
  eisenstein_coeff using evenQuadraticBasis_0_first_coeffs

/-- A basis of the weight-four cusp space for the cubic character modulo seven
with `χ(3) = exp(2πi/3)`. -/
@[cusp_basis_simps] noncomputable def cubicSevenWeightFourBasis :
    Basis (Fin 1) ℂ (cuspFormsWithCharacter 4 Conrey.Level7.Char2.character) := by
  cusp_basis

example : (qExpansion 1 ((cubicSevenWeightFourBasis 0).val : ℍ → ℂ)).coeff 3 =
    cyclotomicValue 6 [0, -7] := by
  eisenstein_coeff using cubicSevenWeightFourBasis_0_first_coeffs

example : first_coeffs 100 ((cubicSevenWeightFourBasis 0).val : ℍ → ℂ) =
    Search.selectedPrefix 7 4 2 (some 99) false true 0 :=
  cubicSevenWeightFourBasis_0_first_coeffs

example : (qExpansion 1 ((cubicSevenWeightFourBasis 0).val : ℍ → ℂ)).coeff 99 = -110 := by
  eisenstein_coeff using cubicSevenWeightFourBasis_0_first_coeffs

-- A local theorem can cover a character presented symbolically. Both
-- declarations must retain exactly the same row of the ordinary selector.
@[cusp_basis_simps] private noncomputable def fromSelection (χ : DirichletCharacter ℂ 7)
    (h : Search.CorrectSelection 7 4 2 χ false true)
    (d : finrank ℂ (cuspFormsWithCharacter 4 χ) = 1) :
    Basis (Fin 1) ℂ (cuspFormsWithCharacter 4 χ) := by cusp_basis

example (χ h d) : first_coeffs 100 ((fromSelection χ h d 0).val : ℍ → ℂ) =
    Search.selectedPrefix 7 4 2 (some 99) false true 0 := fromSelection_0_first_coeffs χ h d

example (χ h d) (x : ℂ) (xs : List ℂ)
    (row : Search.selectedPrefix 7 4 2 (some 99) false true 0 = 0 :: 1 :: x :: xs) :
    (qExpansion 1 ((fromSelection χ h d 0).val : ℍ → ℂ)).coeff 2 = x := by
  eisenstein_coeff using fromSelection_0_first_coeffs χ h d

@[cusp_basis_simps] noncomputable def weightSixty :
    Basis (Fin 5) ℂ (CuspForm 𝒮ℒ 60) := by
  cusp_basis

#print axioms weightSixty
#print_cusp_basis weightSixty 10

#print_cusp_basis evenQuadraticBasis

end WeightTwoCusps.Eisenstein.CuspBasis.Tests
