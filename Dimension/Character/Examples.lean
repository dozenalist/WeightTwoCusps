import Dimension.Character.Input
import Dimension.Character.General
import Dimension.Character.Specializations
import Dimension.Character.Quadratic
import Dimension.Character.WeightTwoFormula
import Dimension.Character.EisensteinBoundary
import Dimension.Character.GenusZeroLevels
import Dimension.Character.OddLevelFour
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! # Executable examples across levels, weights and character orders -/

open WeightTwoCusps WeightTwoCusps.CharacterDimension

-- Principal characters, including the weight-two correction at level one.
#guard cuspDim 2 (by decide) (CharacterKernel.trivial 1) == 0
#guard cuspDim 12 (by decide) (CharacterKernel.trivial 1) == 1
#guard cuspDim 2 (by decide) (CharacterKernel.trivial 54) == 4

-- The odd quadratic character modulo four has opposite parity at weight four.
#guard formula 4 (CharacterKernel.ofIntValued ZMod.χ₄).contains == 0
#guard formula 5 (CharacterKernel.ofIntValued ZMod.χ₄).contains == 1
#guard formula 5 ((CharacterKernel.ofIntValued ZMod.χ₄).changeLevel (by decide : 4 ∣ 12)).contains == 6

example : (Module.finrank ℂ (cuspFormsWithCharacter 7 chiFour) : ℚ) = 2 := by
  have hp : chiFour (-1) = -1 := by
    have h : ZMod.χ₄ (-1) = -1 := by decide
    norm_num [chiFour, MulChar.ringHomComp_apply, h]
  exact (finrank_eq_formula_levelFour_of_odd (CharacterKernel.ofIntValued ZMod.χ₄) hp 7
    (by decide)).trans (by decide +kernel)

example : (Module.finrank ℂ
    (cuspFormsWithCharacter 16 (1 : DirichletCharacter ℂ 18)) : ℚ) = 41 := by
  exact (finrank_eq_formula_principal_genusZero (N := 18) (by decide) 16
    (by decide)).trans (by decide +kernel)

-- At weight five the odd character modulo four has two independent constant terms.
example : Module.finrank ℂ (modFormCharSpace 5 chiFour.toUnitHom) =
    Module.finrank ℂ (cuspFormsWithCharacter 5 chiFour) + 2 := by
  have hp : chiFour (-1) = (-1 : ℂ) ^ (5 : ℤ) := by
    have h : ZMod.χ₄ (-1) = -1 := by decide
    norm_num [chiFour, MulChar.ringHomComp_apply, h]
  rw [finrank_modFormCharSpace_eq_cusp_add (CharacterKernel.ofIntValued ZMod.χ₄) (by decide) hp]
  congr 1

-- The independent weight-two orbit algorithm runs on the even nonprincipal character modulo 8.
#guard quadraticCuspDim (CharacterKernel.ofIntValued ZMod.χ₈) == 0

-- The Legendre character modulo 29 contributes -2 to the quadratic elliptic sum.
private instance : Fact (Nat.Prime 29) := ⟨by decide⟩
#guard formula 2 (CharacterKernel.ofIntValued (quadraticChar (ZMod 29))).contains == 2

set_option maxRecDepth 10000 in
example : Module.finrank ℂ (cuspFormsWithCharacter 2
    ((quadraticChar (ZMod 29)).ringHomComp (Int.castRingHom ℂ))) = 2 := by
  rw [finrank_eq_cuspDim_weightTwo (CharacterKernel.ofIntValued (quadraticChar (ZMod 29)))]
  decide +kernel

-- Discrete logarithms to base 3 modulo 7, reduced modulo 3. The units 1 and 6
-- form the kernel. The two cubic elliptic roots both lie outside the kernel.
private def cubicExponents : (ZMod 7)ˣ →* Multiplicative (ZMod 3) where
  toFun u := Multiplicative.ofAdd
    (if (u : ZMod 7) = 1 ∨ (u : ZMod 7) = 6 then 0
     else if (u : ZMod 7) = 3 ∨ (u : ZMod 7) = 4 then 1 else 2)
  map_one' := by decide
  map_mul' := by decide

#guard ellipticThree (CharacterKernel.ofExponents cubicExponents).contains == -1
#guard formula 4 (CharacterKernel.ofExponents cubicExponents).contains == 1
#guard formula 6 (CharacterKernel.ofExponents cubicExponents).contains == 2

-- The elliptic character sum gives dimension two for this cubic eigenspace.
example : Module.finrank ℂ (cuspFormsWithCharacter 6
    (CharacterKernel.characterOfExponents cubicExponents)) = 2 := by
  exact (finrank_eq_cuspDim (CharacterKernel.ofExponents cubicExponents) 6 (by decide)).trans (by decide +kernel)

-- The conductor-four character induced to level twelve has dimension six at weight five.
example : Module.finrank ℂ (cuspFormsWithCharacter 5
    (DirichletCharacter.changeLevel (by decide : 4 ∣ 12) chiFour)) = 6 := by
  exact (finrank_eq_cuspDim ((CharacterKernel.ofIntValued ZMod.χ₄).changeLevel (by decide : 4 ∣ 12))
    5 (by decide)).trans (by decide +kernel)

-- This calculation uses the theorem valid at every positive level and every character.
#guard weightTwoDim (CharacterKernel.ofExponents cubicExponents) == 0
#guard weightTwoDim (CharacterKernel.ofIntValued ZMod.χ₄) == 0
#guard weightTwoDim (CharacterKernel.trivial 54) == 4

-- The cubic character of conductor seven, induced to level 49.
private noncomputable abbrev chiCubic49 := DirichletCharacter.changeLevel (by decide : 7 ∣ 49)
  (CharacterKernel.characterOfExponents cubicExponents)

private noncomputable abbrev cubic49 : CharacterKernel chiCubic49 :=
  (CharacterKernel.ofExponents cubicExponents).changeLevel (by decide : 7 ∣ 49)

set_option maxRecDepth 10000 in
example : Module.finrank ℂ (cuspFormsWithCharacter 2 chiCubic49) = 1 := by
  rw [finrank_eq_cuspDim_weightTwo cubic49]
  decide +kernel

-- A numerical analytic dimension whose arithmetic is reduced by the Lean kernel.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
-- The kernel reduces the divisor sum and the elliptic root tests at level 54.
example : Module.finrank ℂ (cuspFormsWithCharacter 2 (1 : DirichletCharacter ℂ 54)) = 4 := by
  rw [finrank_eq_cuspDim_weightTwo (CharacterKernel.trivial 54)]
  decide +kernel
