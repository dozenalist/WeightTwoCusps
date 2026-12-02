module

import Eisenstein.Tactic.CuspProduct
import Eisenstein.CuspProduct.Combination
import Eisenstein.CuspProduct.CuspRepresentatives
import Eisenstein.Characters.«4»
import Eisenstein.Characters.«8»
import Eisenstein.LevelOneDelta
import Eisenstein.Tactic.Coefficient
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! # Products of the two weight-three Eisenstein series at level four -/

set_option linter.privateModule false

noncomputable section

open WeightTwoCusps.Eisenstein TauCeti.EisensteinSeries UpperHalfPlane DirichletCharacter

private abbrev chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
private abbrev unitChar := (1 : DirichletCharacter ℂ 1)

private theorem chi4_odd : chi4 (-1) = -1 := by
  change ((-1 : ℤ) : ℂ) = -1
  norm_num

private def chi4Table : CharacterTable chi4 where
  values := ![0, 1, 0, -1]
  correct i := by
    fin_cases i <;> norm_num [chi4, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]

private theorem chi4_primitive : chi4.IsPrimitive := by
  change chi4.conductor = 4
  by_contra hn
  have hd2 : ∀ d : ℕ, d ∣ 4 → d ≠ 4 → d ∣ 2 := by
    intro d hd h
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases d <;> norm_num at *
  obtain ⟨hd, ψ, he⟩ := chi4.factorsThrough_conductor.mono chi4
    (hd2 _ chi4.conductor_dvd_level hn) (by decide : 2 ∣ 4)
  have hv := changeLevel_eq_cast_of_dvd' ψ hd (a := -1) ⟨-1, 0, by norm_num⟩
  simp only [Int.cast_neg, Int.cast_one, ← he, chi4_odd,
    show (-1 : ZMod 2) = 1 by decide, map_one] at hv
  norm_num at hv

private def leftIndex : CharIndex 4 3 where
  u := 1
  v := 4
  t := 1
  psi := unitChar
  phi := chi4
  psi_primitive := isPrimitive_one_level_one
  phi_primitive := chi4_primitive
  parity := by rw [chi4_odd, MulChar.one_apply isUnit_one.neg]; norm_num
  level_dvd := by decide

private def rightIndex : CharIndex 4 3 where
  u := 4
  v := 1
  t := 1
  psi := chi4
  phi := unitChar
  psi_primitive := chi4_primitive
  phi_primitive := isPrimitive_one_level_one
  parity := by rw [chi4_odd, MulChar.one_apply isUnit_one.neg]; norm_num
  level_dvd := by decide

-- One factor can have a nonzero constant only at denominators divisible by four;
-- the other requires an odd denominator.
example : DisjointCuspSupports leftIndex rightIndex := by eisenstein_cusp_product

private noncomputable def weightSixForm := productCuspForm leftIndex rightIndex

example := productCuspFormAtCharacter leftIndex rightIndex (1 : DirichletCharacter ℂ 4)

example : DisjointCuspSupports (indexAtLevel 8 leftIndex) (indexAtLevel 8 rightIndex) := by
  eisenstein_cusp_product

-- Raising the second series by four creates a common allowed denominator at 4.
private def raisedRight : CharIndex 16 3 :=
  { rightIndex with t := 4, level_dvd := by decide }

example : ¬ DisjointCuspSupports (indexAtLevel 16 leftIndex) raisedRight := by
  intro hd
  exact hd 4 (by decide) (by decide)

-- The product is nonzero: its first positive coefficient is -1/4.
example : (qExpansion 1 weightSixForm.1).coeff 1 = -1/4 := by
  change (qExpansion 1 ((leftIndex.form (by decide)).mul (rightIndex.form (by decide)))).coeff 1 = _
  eisenstein_coeff [leftIndex, rightIndex, chi4Table.apply_nat, chi4Table]

-- Vanishing of the right factor at infinity alone cannot certify its square.
example : (qExpansion 1 (rightIndex.form (by decide))).coeff 0 = 0 := by
  eisenstein_coeff [rightIndex]

example : (rightIndex.form (by decide)).mul (rightIndex.form (by decide)) ∉
    ModularForm.cuspFormSubmodule _ _ := index_square_not_cuspidal rightIndex (by decide)

example : ¬ DisjointCuspSupports rightIndex rightIndex := by
  intro h
  exact h 1 (by decide) (by decide)

example : True := by
  fail_if_success
    have : DisjointCuspSupports rightIndex rightIndex := by eisenstein_cusp_product
  trivial

-- A local relation between cusp constants suffices for arbitrary bundled columns.
open scoped MatrixGroups ModularForm in
example {N : ℕ} [NeZero N] {k : ℤ} (χ : DirichletCharacter ℂ N)
    (F G : ModularForm (CongruenceSubgroup.Gamma1 N) k)
    (hF : F ∈ modFormCharSpace k χ.toUnitHom) (hG : G ∈ modFormCharSpace k χ.toUnitHom)
    (h : ∀ γ : SL(2, ℤ), ModularForm.constantTermAt γ F = 2 * ModularForm.constantTermAt γ G) :
    WeightTwoCusps.cuspFormsWithCharacter k χ :=
  cuspFormOfProductSum χ [(1, F), (-2, G)]

-- The same support and character certificates work inside a weighted column.
example : WeightTwoCusps.cuspFormsWithCharacter 6 (1 : DirichletCharacter ℂ 4) :=
  cuspFormOfProductSum _ [(3, (leftIndex.form (by decide)).mul (rightIndex.form (by decide)))]

-- Two copies of a noncuspidal square cancel, leaving the nonzero mixed product.
example : WeightTwoCusps.cuspFormsWithCharacter 6 (1 : DirichletCharacter ℂ 4) :=
  cuspFormOfProductSum _ [
    (1, (leftIndex.form (by decide)).mul (leftIndex.form (by decide))),
    (-1, (leftIndex.form (by decide)).mul (leftIndex.form (by decide))),
    (1, (leftIndex.form (by decide)).mul (rightIndex.form (by decide)))]

-- Neither level-one product vanishes at infinity. Their weighted sum is the GP delta vector.
open WeightTwoCusps.Eisenstein.LevelOne in
private def deltaSum : WeightTwoCusps.cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) :=
  cuspFormOfProductSum _ [
    (200 / 3, (levelOneE 4 (by decide)).mul (levelOneE 8 (by decide))),
    (-147, (levelOneE 6 (by decide)).mul (levelOneE 6 (by decide)))]

example : (deltaSum.val : ℍ → ℂ) = (levelOneDelta.val : ℍ → ℂ) := by
  unfold deltaSum
  rw [cuspFormOfProductSum_coe]
  change _ = (WeightTwoCusps.Eisenstein.LevelOne.deltaModular : ℍ → ℂ)
  simp [productCombination, WeightTwoCusps.Eisenstein.LevelOne.deltaModular,
    ModularForm.coe_mcast]

open WeightTwoCusps.Eisenstein.LevelOne in
example : (levelOneE 6 (by decide)).mul (levelOneE 6 (by decide)) ∉
    ModularForm.cuspFormSubmodule _ _ := by
  apply mul_not_mem_cuspFormSubmodule _ _ 1
  all_goals
    rw [constantTermAt_levelOne]
    have h : (qExpansion 1 (levelOneE 6 (by decide))).coeff 0 = -(1/504) := by eisenstein_coeff
    rw [h]
    norm_num

open scoped MatrixGroups

private def infinityAndZero : Fin 2 → SL(2, ℤ) := ![1, ModularGroup.S]

-- For the primitive character only infinity and zero can have a nonzero constant.
private theorem coversLevelFourChar3 :
    CoversSingularCusps Conrey.Level4.Char3.kernel infinityAndZero := by
  unfold CoversSingularCusps
  decide +kernel

example : CoversSingularCusps Conrey.Level8.Char3.kernel infinityAndZero := by
  unfold CoversSingularCusps
  decide +kernel

-- At level four the principal character also needs the cusp of denominator two.
example : ¬ CoversSingularCusps Conrey.Level4.Char1.kernel infinityAndZero := by
  unfold CoversSingularCusps
  decide +kernel

-- Cancellation at these two matrices certifies the full combination F - 2G.
example {k : ℤ} (F G : ModularForm (CongruenceSubgroup.Gamma1 4) k)
    (hF : F ∈ modFormCharSpace k Conrey.Level4.Char3.character.toUnitHom)
    (hG : G ∈ modFormCharSpace k Conrey.Level4.Char3.character.toUnitHom)
    (hc : ∀ i, ModularForm.constantTermAt (infinityAndZero i) F =
      2 * ModularForm.constantTermAt (infinityAndZero i) G) :
    WeightTwoCusps.cuspFormsWithCharacter k Conrey.Level4.Char3.character := by
  apply cuspFormOfProductSumAtRepresentatives Conrey.Level4.Char3.kernel infinityAndZero
    coversLevelFourChar3 [(1, F), (-2, G)] (by eisenstein_sum_character)
  intro i
  change 1 * ModularForm.constantTermAt _ F + (-2 * ModularForm.constantTermAt _ G + 0) = 0
  rw [hc i]
  ring
