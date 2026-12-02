module

import Eisenstein.Characters.«7»
import Eisenstein.CuspBasis

/-! An on-demand four-dimensional basis in the even quadratic character modulo eight. -/

set_option linter.privateModule false

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane Module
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
noncomputable def cubicSevenWeightFourBasis :
    Basis (Fin 1) ℂ (cuspFormsWithCharacter 4 Conrey.Level7.Char2.character) := by
  sorry


open MatrixGroups

open MatrixGroups


@[cusp_basis_simps] noncomputable def bla :
    Basis (Fin 1) ℂ (CuspForm (𝒮ℒ) 12) := by
  cusp_basis

#print_cusp_basis bla 10

#print_cusp_basis evenQuadraticBasis 10

end WeightTwoCusps.Eisenstein.CuspBasis.Tests
