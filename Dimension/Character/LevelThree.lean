module

public import Dimension.Character.CharacterProducts
public import Dimension.Character.CharacterSturm
public import Dimension.Character.Input
public import Dimension.Character.WeightTwoFormula
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Cohen–Oesterlé formula at level three

There are two independent Eisenstein boundary values in every compatible weight
at least three. Multiplication by the two weight-three Eisenstein forms changes
the character by the Legendre character and grows dimension at the Sturm rate.
-/

@[expose] public noncomputable section
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

private abbrev chiThree := (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

private theorem chiThree_neg : chiThree (-1) = -1 := by
  have h : quadraticChar (ZMod 3) (-1) = -1 := by decide
  rw [chiThree, MulChar.ringHomComp_apply, h, map_neg, map_one]

private theorem cuspTerm_three {χ : DirichletCharacter ℂ 3} (K : CharacterKernel χ) :
    cuspTerm K.contains = 2 := by
  rw [cuspTerm_eq, show Nat.divisors 3 = {1,3} by decide +kernel]
  norm_num

private theorem two_le_three (k : ℕ) (hk : 3 ≤ k) (χ : DirichletCharacter ℂ 3)
    (hp : χ (-1) = (-1 : ℂ)^k) :
    2 ≤ Module.finrank ℂ (modFormCharSpace (k : ℤ) χ.toUnitHom) := by
  rw [finrank_modFormCharSpace_eq_cusp_add (CharacterKernel.ofCharacter χ)
    (by exact_mod_cast hk) (by simpa using hp), cuspTerm_three]
  omega

private theorem untwist_three (χ : DirichletCharacter ℂ 3) :
    (χ * chiThree).toUnitHom * chiThree.toUnitHom = χ.toUnitHom := by
  ext u
  have hu : ∀ v : (ZMod 3)ˣ, v = 1 ∨ v = -1 := by decide
  rcases hu u with rfl | rfl
  · simp
  · change (χ * chiThree) (-1) * chiThree (-1) = χ (-1)
    rw [MulChar.mul_apply, chiThree_neg]
    ring

private theorem lower_three (k : ℕ) (hk : 3 ≤ k) (χ : DirichletCharacter ℂ 3)
    (hp : χ (-1) = (-1 : ℂ)^k) :
    k/3 + 1 ≤ Module.finrank ℂ (modFormCharSpace (k : ℤ) χ.toUnitHom) := by
  induction k using Nat.strong_induction_on generalizing χ with
  | h k ih =>
    by_cases small : k < 6
    · have h := two_le_three k hk χ hp
      omega
    obtain ⟨j, hj, rfl⟩ : ∃ j, 3 ≤ j ∧ k = j + 3 := ⟨k-3, by omega, by omega⟩
    have htw : (χ * chiThree) (-1) = (-1 : ℂ)^j := by
      rw [MulChar.mul_apply, chiThree_neg, hp, pow_add]
      ring
    have hl := ih j (by omega) hj (χ * chiThree) htw
    have hE := two_le_three 3 (by decide) chiThree (chiThree_neg.trans (by norm_num))
    have h := finrank_modFormCharSpace_lt_add (k := (j : ℤ))
      (α := (χ * chiThree).toUnitHom) hE (by omega)
    rw [untwist_three] at h
    have growth : Module.finrank ℂ (modFormCharSpace (j : ℤ) (χ * chiThree).toUnitHom) <
        Module.finrank ℂ (modFormCharSpace ((j + 3 : ℕ) : ℤ) χ.toUnitHom) := by
      rw [Nat.cast_add]
      exact h
    exact (show (j+3)/3+1 ≤ (j/3+1)+1 by omega).trans ((Nat.succ_le_succ hl).trans growth)

/-- At positive compatible weights `k ≥ 3` the cusp dimension at level three is
`⌊k/3⌋ - 1`, for both the principal and Legendre characters. -/
theorem finrank_levelThree_of_parity (k : ℕ) (hk : 3 ≤ k) (χ : DirichletCharacter ℂ 3)
    (hp : χ (-1) = (-1 : ℂ)^k) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = k/3 - 1 := by
  have hl := lower_three k hk χ hp
  have hu := finrank_modFormCharSpace_le_sturm k χ
  have idx : ((Gamma0 3).index : ℚ) = indexTerm 3 := CongruenceIndex.Gamma0_index' 3
  rw [show indexTerm 3 = 4 by decide +kernel] at idx
  rw [show (Gamma0 3).index = 4 by exact_mod_cast idx] at hu
  have hd := finrank_modFormCharSpace_eq_cusp_add (k := (k : ℤ)) (CharacterKernel.ofCharacter χ)
    (by exact_mod_cast hk) (by simpa using hp)
  rw [cuspTerm_three] at hd
  omega

/-- The exact rational divisor formula at level three, uniformly in character and weight. -/
theorem finrank_eq_formula_levelThree {χ : DirichletCharacter ℂ 3} (K : CharacterKernel χ)
    (k : ℕ) (hk : 2 ≤ k) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  apply (finrank_eq_formula_iff_weights_three_to_sixteen K).mpr _ k hk
  intro i hl hu hp
  have h₂ : ellipticTwo K.contains = 0 := by
    rw [ellipticTwo, show Finset.univ.filter (fun x : ZMod 3 ↦ x ^ 2 + 1 = 0) = ∅ by decide]
    simp
  have h₃ : ellipticThree K.contains = 1 := by
    rw [ellipticThree, show Finset.univ.filter (fun x : ZMod 3 ↦ x^2+x+1 = 0) = {1} by decide,
      Finset.sum_singleton]
    have h : K.contains 1 = true := by simpa using (K.mem_iff 1).mpr (by simp)
    simp [h]
  rw [finrank_levelThree_of_parity i hl χ hp, formula, ite_eq_left ((parityTest_iff K i).mpr hp),
    h₂, h₃, cuspTerm_three, show indexTerm 3 = 4 by decide +kernel]
  simp only [show i ≠ 2 by omega, false_and, ite_false, zero_add, mul_zero, add_zero]
  interval_cases i <;> decide +kernel

end WeightTwoCusps.CharacterDimension

