module

import Eisenstein.CuspBasis
import Eisenstein.Characters.«17»
import Eisenstein.LevelEightThree

/-! Character equalities can transport the membership and dimension proofs while the
resulting declarations and their generated coefficient lemmas retain the requested type. -/

set_option linter.privateModule false

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Tests

noncomputable section

-- The named order-sixteen character requires no stored selection or membership witness.
@[cusp_basis_simps] def levelSeventeenWeightThree :
    Module.Basis (Fin 2) ℂ (cuspFormsWithCharacter 3 Conrey.Level17.Char3.character) := by
  cusp_basis

example : first_coeffs 100 ((levelSeventeenWeightThree 0).val : ℍ → ℂ) =
    Search.selectedPrefix 17 3 3 (some 99) false true 0 :=
  levelSeventeenWeightThree_0_first_coeffs

example : first_coeffs 100 ((levelSeventeenWeightThree 1).val : ℍ → ℂ) =
    Search.selectedPrefix 17 3 3 (some 99) false true 1 :=
  levelSeventeenWeightThree_1_first_coeffs

@[cusp_basis_simps] def identifiedBasis (χ : DirichletCharacter ℂ 2) (h : χ = 1) :
    Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter 8 χ) := by
  cusp_basis +upper_triangular (conrey := 1)

example (χ : DirichletCharacter ℂ 2) (h : χ = 1) :
    (qExpansion 1 ((identifiedBasis χ h 0).val : ℍ → ℂ)).coeff 2 = -8 := by
  eisenstein_coeff using identifiedBasis_0_first_coeffs χ h

@[cusp_form_simps] def identifiedForm (χ : DirichletCharacter ℂ 2) (h : 1 = χ) :
    cuspFormsWithCharacter 8 χ := by
  cusp_form_from_coeffs [0, 1, -8]

example (χ : DirichletCharacter ℂ 2) (h : 1 = χ) :
    first_coeffs 3 (identifiedForm χ h).val = [0, 1, -8] :=
  identifiedForm_first_coeffs χ h

-- The zero-dimensional reconstruction has its own dimension proof.
example (χ : DirichletCharacter ℂ 2) (h : χ = 1) : cuspFormsWithCharacter 3 χ := by
  cusp_form_from_coeffs [0] (conrey := 1)

private abbrev oddAlias := Conrey.Level8.Char3.character

open Weight3.Level8.Char3 in
example (f : modFormCharSpace 1 oddAlias.toUnitHom) (hf : (f.val : ℍ → ℂ) = weightOneFactor) :
    Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter 3 oddAlias) := by
  cusp_basis (membership := exact membershipOfWeightOne f hf)

end
end WeightTwoCusps.Eisenstein.CuspBasis.Tests
