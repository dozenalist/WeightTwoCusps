module

public import Dimension.Character.EllipticCycles
public import Dimension.Character.BoundaryValues
public import Dimension.Character.WeightTwoOrbits
public import Dimension.Character.WeightTwoShift
import Mathlib.Tactic

/-! # The Cohen–Oesterlé dimension formula in weight two

The character genus relation counts admissible cycles of the two elliptic
generators and the cusp translation. The elliptic cycles give the root sums
and the translation cycles give the conductor-restricted cusp sum.
-/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- The exact rational divisor formula for the analytic weight-two character space. -/
theorem finrank_eq_formula_weightTwo (K : CharacterKernel χ) :
    (Module.finrank ℂ (cuspFormsWithCharacter 2 χ) : ℚ) = formula 2 K.contains := by
  classical
  by_cases he : χ (-1) = 1
  · have hv := weightTwo_character_genus χ.toUnitHom (Units.ext he)
    rw [singularCycleCount_T K] at hv
    have h₂ := two_mul_singularCycleCount K he
    have h₃ := three_mul_singularCycleCount K he
    have hpar := (parityTest_iff K 2).mpr (by simpa using he)
    have htr : trivialOnReductionKernel K.contains 1 = true ↔ χ.toUnitHom = 1 := by
      simp only [trivialOnReductionKernel, decide_eq_true_eq, Nat.mod_one, forall_const, K.mem_iff]
      exact ⟨fun h ↦ MonoidHom.ext fun u ↦ Units.ext (h u),
        fun h u ↦ congrArg Units.val (DFunLike.congr_fun h u)⟩
    rw [formula, ite_eq_left hpar]
    change (Module.finrank ℂ (cuspFormCharSpace 2 χ.toUnitHom) : ℚ) = _
    have hi : ((Gamma0 N).index : ℚ) = indexTerm N := CongruenceIndex.Gamma0_index' N
    simp only [true_and, htr]
    by_cases ht : χ.toUnitHom = 1
    all_goals
      first | rw [ite_eq_left ht] at hv ⊢ | rw [ite_eq_right ht] at hv ⊢
      have h := congrArg (Nat.cast : ℕ → ℚ) hv
      push_cast at h
      norm_num only [gammaFour, gammaThree, ite_false, ite_true]
      linarith only [h, hi, h₂, h₃]
  · have hp : χ (-1) ≠ (-1 : ℂ) ^ (2 : ℕ) := by simpa using he
    rw [finrank_cuspFormsWithCharacter_of_parity (by simpa using he), Nat.cast_zero,
      formula, ite_eq_right ((parityTest_iff K 2).not.mpr hp)]

/-- The classical conductor and character-sum formula, without choosing a kernel table. -/
theorem finrank_eq_cohenOesterle_weightTwo (he : χ (-1) = 1) :
    (Module.finrank ℂ (cuspFormsWithCharacter 2 χ) : ℂ) = cohenOesterle 2 χ := by
  let K := CharacterKernel.ofCharacter χ
  rw [← formula_eq_cohenOesterle K (by simpa using he), ← finrank_eq_formula_weightTwo K]
  norm_cast

/-- The fast kernel-table evaluator gives the analytic dimension for every character
at every positive level in weight two. -/
theorem finrank_eq_cuspDim_weightTwo (K : CharacterKernel χ) :
    Module.finrank ℂ (cuspFormsWithCharacter 2 χ) = cuspDim 2 (by decide) K := by
  rw [cuspDim, ← finrank_eq_formula_weightTwo K, Nat.floor_natCast]

/-- The orbit and divisor algorithms agree for every kernel table. -/
theorem weightTwoDim_eq_cuspDim (K : CharacterKernel χ) :
    weightTwoDim K = cuspDim 2 (by decide) K :=
  (finrank_eq_weightTwoDim K).symm.trans (finrank_eq_cuspDim_weightTwo K)

/-- Only the compatible weights from three through sixteen remain in the finite
criterion for the general exact dimension formula. -/
theorem finrank_eq_formula_iff_weights_three_to_sixteen (K : CharacterKernel χ) :
    (∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains) ↔
      ∀ k : ℕ, 3 ≤ k → k ≤ 16 → χ (-1) = (-1 : ℂ) ^ k →
        (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  rw [finrank_eq_formula_iff_through_sixteen]
  refine ⟨fun h k hk hu _ ↦ h k (by omega) hu, fun h k hk hu ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk
  · exact finrank_eq_formula_weightTwo K
  by_cases hp : χ (-1) = (-1 : ℂ) ^ k
  · exact h k hk hu hp
  rw [finrank_cuspFormsWithCharacter_of_parity (by simpa using hp), Nat.cast_zero,
    formula, ite_eq_right ((parityTest_iff K k).not.mpr hp)]

/-- For a nonprincipal character the step from two to fourteen has no exceptional
term. Once it reaches the index, monotonicity forces the step from four to sixteen. -/
theorem finrank_eq_formula_iff_nonprincipal_through_fifteen (K : CharacterKernel χ) (hn : χ ≠ 1) :
    (∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains) ↔
      ∀ k : ℕ, 3 ≤ k → k ≤ 15 → χ (-1) = (-1 : ℂ) ^ k →
        (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  rw [finrank_eq_formula_iff_weights_three_to_sixteen K]
  refine ⟨fun h k hk hu ↦ h k hk (by omega), fun base k hk hu hp ↦ ?_⟩
  by_cases hs : k ≤ 15
  · exact base k hk hs hp
  obtain rfl : k = 16 := by omega
  have he : χ (-1) = 1 := hp.trans (by norm_num)
  have hN : N ≠ 1 := by
    rintro rfl
    exact hn (DirichletCharacter.level_one χ)
  have hone : trivialOnReductionKernel K.contains 1 = true ↔ χ = 1 := by
    rw [trivialOnReductionKernel_iff K (one_dvd _), Nat.dvd_one,
      DirichletCharacter.eq_one_iff_conductor_eq_one]
  have inc (j : ℕ) (hj : Even j) : weightIncrement j K.contains = indexTerm N := by
    simp [weightIncrement, (parityTest_iff K j).mpr (he.trans hj.neg_one_pow.symm), hone, hn]
  have h₂ : (Module.finrank ℂ (cuspFormsWithCharacter 14 χ) : ℚ) =
      Module.finrank ℂ (cuspFormsWithCharacter 2 χ) +
        (Module.finrank ℂ (discriminantQuotient 2 χ) : ℚ) := by
    exact_mod_cast finrank_add_twelve 2 χ
  have h14 : (Module.finrank ℂ (cuspFormsWithCharacter 14 χ) : ℚ) = formula 14 K.contains :=
    base 14 (by decide) (by decide) (he.trans (by norm_num))
  rw [h14, finrank_eq_formula_weightTwo K, show (14 : ℕ) = 2 + 12 from rfl,
    formula_add_twelve, inc 2 (by decide)] at h₂
  have hm : (Module.finrank ℂ (discriminantQuotient 2 χ) : ℚ) ≤
      Module.finrank ℂ (discriminantQuotient 4 χ) := by
    exact_mod_cast finrank_discriminantQuotient_le_add_two hN 2 χ
  rw [← add_left_cancel h₂] at hm
  have h₄ := le_antisymm (finrank_discriminantQuotient_le_indexTerm 4 χ) hm
  have h₁₆ : (Module.finrank ℂ (cuspFormsWithCharacter 16 χ) : ℚ) =
      Module.finrank ℂ (cuspFormsWithCharacter 4 χ) +
        (Module.finrank ℂ (discriminantQuotient 4 χ) : ℚ) := by
    exact_mod_cast finrank_add_twelve 4 χ
  have h4 : (Module.finrank ℂ (cuspFormsWithCharacter 4 χ) : ℚ) = formula 4 K.contains :=
    base 4 (by decide) (by decide) (he.trans (by norm_num))
  change (Module.finrank ℂ (cuspFormsWithCharacter 16 χ) : ℚ) = formula 16 K.contains
  rw [h₁₆, h4, h₄,
    show (16 : ℕ) = 4 + 12 from rfl, formula_add_twelve, inc 4 (by decide)]

end WeightTwoCusps.CharacterDimension
