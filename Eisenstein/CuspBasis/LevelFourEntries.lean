module

public import Eisenstein.CuspBasis.LevelFourCertificate
public import Eisenstein.FactorConstants

/-! # Exact GP matrix entries at weight seven and level four -/

public noncomputable section

open UpperHalfPlane TauCeti.EisensteinSeries
open scoped ModularForm MatrixGroups

namespace WeightTwoCusps.Eisenstein.Weight7.Level4.Char3

open Conrey.Level4.Char3 (character)

private theorem addCharFour (x : ZMod 4) : ZMod.stdAddChar x = Complex.I ^ x.val := by
  have h := stdAddChar_natCast 4 x.val
  rw [ZMod.natCast_zmod_val] at h
  rw [h]
  congr 1
  have h1 := ZMod.stdAddChar_coe (N := 4) 1
  norm_num only [Int.cast_one, Nat.cast_ofNat, mul_one] at h1
  rw [h1]
  conv_rhs => rw [← Complex.exp_pi_div_two_mul_I]
  congr 1
  ring

theorem fourth_root : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
  rw [addCharFour]
  exact pow_one _

private theorem bernoulli_five (x : ℚ) :
    (Polynomial.bernoulli 5).eval x = x^5 - 5/2*x^4 + 5/3*x^3 - x/6 := by
  norm_num [Polynomial.bernoulli, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    bernoulli, Tactic.bernoulli'_ofNat, Finset.sum_range_succ, show Nat.choose 5 2 = 10 by decide]
  ring

private theorem high_constant_S :
    ModularForm.constantTermAt ModularGroup.S (atZeroIndex.form (by decide)) =
      -(5 / 2048) * Complex.I := by
  have h := constantTermAt_raised_finite (N := 4) 5 1 character
    (1 : DirichletCharacter ℂ 1) (by decide) (by decide) ModularGroup.S
  rw [CharIndex.form_def]
  refine h.trans ?_
  have hg : gaussSum (1 : DirichletCharacter ℂ 1)⁻¹ ZMod.stdAddChar = 1 := by
    simp [gaussSum, Tactic.modOne_apply]
    change ZMod.stdAddChar (0 : ZMod 1) = 1
    exact AddChar.map_zero_eq_one _
  have hw (a : ZMod (4*1)) : constantRowWeight character (1 : DirichletCharacter ℂ 1) a =
      character (a.val : ZMod 4) := by
    simp only [constantRowWeight, inv_one, Tactic.modOne_apply, mul_one, ZMod.castHom_apply,
      ZMod.cast_eq_val]
  have sumFour (f : ZMod (4*1) → ℂ) : ∑ a, f a = f 0 + f 1 + f 2 + f 3 :=
    Fin.sum_univ_four _
  have chi₂ : character (2 : ZMod 4) = 0 := by
    rw [Conrey.Level4.Char3.apply_table]
    exact ite_eq_right (by decide)
  have chi₀ : character (0 : ZMod 4) = 0 := by
    rw [Conrey.Level4.Char3.apply_table]
    exact ite_eq_right (by decide)
  have chi₃ : character (3 : ZMod 4) = -1 := Conrey.Level4.Char3.at_neg_one
  have dft (b : ZMod (4*1)) : ZMod.dft (constantRowWeight character 1) b =
      ![0, -2 * Complex.I, 0, 2 * Complex.I] (show Fin 4 from b) := by
    rw [ZMod.dft_apply, sumFour]
    simp only [hw, smul_eq_mul]
    change _ * character 0 + _ * character 1 + _ * character 2 + _ * character 3 = _
    rw [chi₀, map_one, chi₂, chi₃]
    have e (x : ZMod (4*1)) : ZMod.stdAddChar x = Complex.I ^ x.val := addCharFour x
    simp only [e, mul_zero, zero_add, mul_one, add_zero]
    fin_cases b
    · change Complex.I^0 + Complex.I^0 * (-1) = 0
      ring
    · change Complex.I^3 + Complex.I^1 * (-1) = -2 * Complex.I
      simp [pow_succ, Complex.I_mul_I]
      ring
    · change Complex.I^2 + Complex.I^2 * (-1) = 0
      ring
    · change Complex.I^1 + Complex.I^3 * (-1) = 2 * Complex.I
      simp [pow_succ, Complex.I_mul_I]
      ring
  have frac (b : ZMod (4*1)) : residueFraction b =
      ![(1 : ℚ), 1/4, 1/2, 3/4] (show Fin 4 from b) := by
    fin_cases b <;> decide +kernel
  simp only [PNat.val_ofNat, hg, sumFour, dft, bernoulli_five, frac]
  norm_num [ModularGroup.S, Int.gcd, Tactic.modOne_apply, Conrey.Level4.Char3.at_neg_one, eq_ratCast]
  ring

private theorem column_prefix (i : Fin 4) : first_coeffs 3 ((columns i).val : ℍ → ℂ) =
    ![[0, 1/24, 5/3], [5/96, 31/24, 55/24], [0, 1/8, 3], [5/32, 11/8, 39/8]] i := by
  have single (f : ℍ → ℂ) : productCombination [(1, f)] = f := by simp [productCombination]
  have h1 : first_coeffs 3 (productCombination [(1, product1)]) = [0, 1/24, 5/3] := by
    cusp_basis_check_prefix
  have h2 : first_coeffs 3 (productCombination [(1, product2)]) = [5/96, 31/24, 55/24] := by
    cusp_basis_check_prefix
  have h3 : first_coeffs 3 (productCombination [(1, product3)]) = [0, 1/8, 3] := by
    cusp_basis_check_prefix
  have h4 : first_coeffs 3 (productCombination [(1, product4)]) = [5/32, 11/8, 39/8] := by
    cusp_basis_check_prefix
  simp only [single] at h1 h2 h3 h4
  rw [columns_coe]
  fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4

/-- Rows are the first and second Fourier coefficients, in GP product order. -/
theorem fourier_entries : productFourierMatrix degrees columns =
    !![1/24, 31/24, 1/8, 11/8; 5/3, 55/24, 3, 39/8] := by
  ext r i
  change (qExpansion 1 ((columns i).val : ℍ → ℂ)).coeff (degrees r) = _
  fin_cases r <;> fin_cases i <;> exact coeff_of_prefix (column_prefix _) _ (by decide)

/-- At zero the nonzero constants are imaginary. At infinity they are rational. -/
theorem boundary_entries : productBoundaryMatrix representatives columns =
    !![5*Complex.I/98304, 0, 5*Complex.I/65536, 0; 0, 5/96, 0, 5/32] := by
  have hi : ModularForm.constantTermAt ModularGroup.S (atInfinityIndex.form (by decide)) = 0 := by
    by_contra hn
    exact (by decide +kernel : ¬ AllowsDenominator atInfinityIndex 1)
      (allowsDenominator_gcd_level _ (support_of_constantTermAt_ne_zero _ _ ModularGroup.S hn))
  have zero (t : ℕ+) (ht : (t : ℕ) ∣ 4) (a : CharIndex 4 5) (hc) :
      ModularForm.constantTermAt ModularGroup.S (column t ht a hc).val =
        ((Rat.cast : ℚ → ℂ) ((-1/24) * (1 - 1/(t : ℕ)))) *
          ModularForm.constantTermAt ModularGroup.S (a.form (by decide)) := by
    rw [column_constant, correction_constant]
    norm_num [ModularGroup.S, Int.gcd]
  have inf (i : Fin 4) : ModularForm.constantTermAt 1 (columns i).val =
      (qExpansion 1 ((columns i).val : ℍ → ℂ)).coeff 0 := by
    rw [ModularForm.constantTermAt_eq_valueAtInfty, ModularForm.coe_translate, map_one,
      SlashAction.slash_one, qExpansion_coeff_zero one_pos
        (ModularFormClass.analyticAt_cuspFunction_zero (columns i).val one_pos
          (TauCeti.one_mem_strictPeriods_Gamma1_map 4))
        (SlashInvariantFormClass.periodic_comp_ofComplex (columns i).val
          (TauCeti.one_mem_strictPeriods_Gamma1_map 4))]
  ext r i
  fin_cases r
  · change ModularForm.constantTermAt ModularGroup.S (columns i).val = _
    fin_cases i
    · refine (zero 2 (by decide) atZeroIndex zeroCharacter).trans ?_
      rw [high_constant_S]
      change _ = 5 * Complex.I / 98304
      norm_num [PNat.val_ofNat]
      ring
    · refine (zero 2 (by decide) atInfinityIndex infinityCharacter).trans ?_
      change _ = 0
      rw [hi, mul_zero]
    · refine (zero 4 (by decide) atZeroIndex zeroCharacter).trans ?_
      rw [high_constant_S]
      change _ = 5 * Complex.I / 65536
      norm_num [PNat.val_ofNat]
      ring
    · refine (zero 4 (by decide) atInfinityIndex infinityCharacter).trans ?_
      change _ = 0
      rw [hi, mul_zero]
  · change ModularForm.constantTermAt 1 (columns i).val = _
    rw [inf]
    fin_cases i <;> exact coeff_of_prefix (column_prefix _) _ (by decide)

end WeightTwoCusps.Eisenstein.Weight7.Level4.Char3
