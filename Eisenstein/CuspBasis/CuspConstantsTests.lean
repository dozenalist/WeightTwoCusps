module

import Eisenstein.CuspBasis.CuspConstants

/-! Level-two membership, including cancellation at the cusp zero. -/

noncomputable section
open UpperHalfPlane WeightTwoCusps WeightTwoCusps.Eisenstein

private abbrev factor (w t : ℕ+) :=
  productFactor w (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t

private abbrev levelTwoSum (x y z : ℂ) := productCombination [
  (x, productColumn 8 1 (factor 2 2) (factor 6 1)),
  (y, productColumn 8 1 (factor 2 2) (factor 6 2)),
  (z, productColumn 8 1 (factor 4 1) (factor 4 1))]

example : ∃ f : cuspFormsWithCharacter 8 (1 : DirichletCharacter ℂ 2),
    (f.val : ℍ → ℂ) = levelTwoSum 43 (-64) (-100) := by
  cusp_basis_member

example : ∃ f : cuspFormsWithCharacter 8 (1 : DirichletCharacter ℂ 2),
    (f.val : ℍ → ℂ) = levelTwoSum 520128 (-774144) (-1209600) := by
  cusp_basis_member

-- The two constant terms coincide at infinity but differ at the cusp zero.
example : True := by
  fail_if_success
    have : ∃ f : cuspFormsWithCharacter 8 (1 : DirichletCharacter ℂ 2),
        (f.val : ℍ → ℂ) = productCombination [
          (1, productColumn 8 1 (factor 4 1) (factor 4 1)),
          (-1, productColumn 8 1 (factor 4 2) (factor 4 2))] := by
      cusp_basis_member
  trivial

private abbrev chi4 := CharacterKernel.characterOfExponents (exponentTableHom 4 2
  [0,0,0,1] (by decide +kernel) (by decide +kernel))

private abbrev mixedColumn (t : ℕ+) := productColumn 7 1 (factor 2 t)
  (productFactor 5 (1 : DirichletCharacter ℂ 1) chi4 1)

-- Both columns vanish at infinity. At the cusp zero the correction constants
-- are proportional to 1/2 and 3/4, so the two coefficients matter.
example : ∃ f : cuspFormsWithCharacter 7 chi4, (f.val : ℍ → ℂ) =
    productCombination [(-8, mixedColumn 2), (16 / 3, mixedColumn 4)] := by
  cusp_basis_member

example : True := by
  fail_if_success
    have : ∃ f : cuspFormsWithCharacter 7 chi4, (f.val : ℍ → ℂ) =
        productCombination [(-8, mixedColumn 2), (16, mixedColumn 4)] := by
      cusp_basis_member
  trivial

private abbrev chi8odd := CharacterKernel.characterOfExponents (exponentTableHom 8 2
  [0,0,0,0,0,1,0,1] (by decide +kernel) (by decide +kernel))

private abbrev chi8even := CharacterKernel.characterOfExponents (exponentTableHom 8 2
  [0,0,0,1,0,1,0,0] (by decide +kernel) (by decide +kernel))

-- At level eight, the raised character modulo four times the odd character
-- modulo eight is the even character of conductor eight.
example : ∃ f : cuspFormsWithCharacter 6 chi8even, (f.val : ℍ → ℂ) =
    productCombination [(3, productColumn 6 1
      (productFactor 3 (1 : DirichletCharacter ℂ 1) chi8odd 1)
      (productFactor 3 chi4 (1 : DirichletCharacter ℂ 1) 2))] := by
  cusp_basis_member
