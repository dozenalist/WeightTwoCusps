/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # Fourier coefficients of a weight-two Eisenstein row sum

The ordered sum first sums each horizontal row and then sums over rows.
The Lipschitz formula applies to each positive row at weight two. The parity
and divisor-regrouping arguments below adapt Tau Ceti's character Eisenstein
expansion to a modular form given by this summable family of rows.
-/

public noncomputable section

open Complex ZMod EisensteinSeries ModularForm CongruenceSubgroup
open UpperHalfPlane hiding I
open TauCeti.EisensteinSeries
open scoped Real MatrixGroups

namespace WeightTwoCusps.Eisenstein

variable {u v N : ℕ} [NeZero v] (ψ : DirichletCharacter ℂ u)
  (φ : DirichletCharacter ℂ v) {k : ℕ}

private def HasRows (k : ℕ) (F : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, F z = ∑' c : ℤ, ψ c * ∑' d : ℤ,
    φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) ∧
    Summable fun c : ℤ ↦ ψ c * ∑' d : ℤ,
      φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ))

omit [NeZero v] in
/-- Negating the row index `c` multiplies the row sum by `φ⁻¹(-1) (-1)^k`. -/
private lemma tsum_row_neg (z : ℍ) (c : ℤ) :
    ∑' d : ℤ, φ⁻¹ d * (((v * -c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) =
      φ⁻¹ (-1) * (-1) ^ k * ∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) := by
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  have h : ((v * -c : ℤ) : ℂ) * z + ((-d : ℤ) : ℂ) = -(((v * c : ℤ) : ℂ) * z + d) := by
    push_cast
    ring
  rw [Equiv.neg_apply, h, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, neg_pow, mul_inv,
    Int.cast_neg, ← neg_one_mul (d : ZMod v), map_mul]
  have h1 : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by
    rw [← inv_pow]
    norm_num
  rw [h1]
  ring

/-- The row sum at `c ≥ 1`, by the Lipschitz formula along residue classes modulo `v`. -/
private lemma tsum_row_pnat (hk : 2 ≤ k) (z : ℍ) (c : ℕ+) :
    ∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) =
      (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * ∑' m : ℕ+,
        𝓕 ⇑(φ⁻¹) (-(m : ZMod v)) * (m : ℂ) ^ (k - 1) * cexp (2 * π * I * z) ^ (c * m : ℕ) := by
  let w : ℍ := ⟨((v * c : ℕ) : ℂ) * z, by
    simpa using mul_pos (Nat.cast_pos.mpr (mul_pos (NeZero.pos v) c.pos)) z.2⟩
  have hw : (((v * c : ℤ) : ℂ) * z) = (w : ℂ) := by
    simp [w]
  simp_rw [hw]
  rw [qExpansion_identity_zmod (⇑φ⁻¹) hk w]
  congr 1
  refine tsum_congr fun m ↦ ?_
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  rw [pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 2
  simp only [w]
  push_cast
  field_simp

/-- **Parity folding.** Under `ψ(-1) φ(-1) = (-1)^k`, the rows `c` and `-c` of the Eisenstein
series with character contribute equally. -/
private lemma foldRows (hk : 2 ≤ k) (F : ℍ → ℂ)
    (hrows : HasRows ψ φ k F) (hpar : ψ (-1) * φ (-1) = (-1) ^ k) (z : ℍ) :
    F z = ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ)) +
      2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * ∑' c : ℕ+, ∑' m : ℕ+,
        ψ c * 𝓕 ⇑(φ⁻¹) (-(m : ZMod v)) * (m : ℂ) ^ (k - 1) *
          cexp (2 * π * I * z) ^ (c * m : ℕ) := by
  obtain ⟨h, hs⟩ := hrows z
  -- `φ⁻¹(-1) = φ(-1)`, as `φ(-1)² = 1`
  have hφ : φ⁻¹ (-1) = φ (-1) := by
    rw [MulChar.inv_apply_eq_inv']
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, neg_one_mul, neg_neg, map_one])
  have heven : Function.Even fun c : ℤ ↦
      ψ c * ∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) := by
    intro c
    have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
      rw [sq, ← mul_pow, neg_one_mul, neg_neg, one_pow]
    simp only
    rw [tsum_row_neg φ z c, Int.cast_neg, ← neg_one_mul (c : ZMod u), map_mul, hφ]
    linear_combination
      (ψ c * (∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ))) * (-1) ^ k) * hpar +
        (ψ c * ∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ))) * hsq
  have hrow (c : ℕ+) : ψ (c : ℤ) * ∑' d : ℤ, φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(k : ℤ)) =
      (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) * ∑' m : ℕ+,
        ψ c * 𝓕 ⇑(φ⁻¹) (-(m : ZMod v)) * (m : ℂ) ^ (k - 1) *
          cexp (2 * π * I * z) ^ (c * m : ℕ) := by
    rw [tsum_row_pnat φ (by omega) z c, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun m ↦ by push_cast; ring
  rw [h, tsum_int_eq_zero_add_two_mul_tsum_pnat heven hs, tsum_congr hrow, tsum_mul_left]
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_add, nsmul_eq_mul, Nat.cast_ofNat,
    add_right_inj]
  ring

/-- Regroup the positive horizontal rows by the product of their two Fourier indices. -/
private theorem rows_coeff (hk : 2 ≤ k) (F : ModularForm (Gamma1 N) k) (hrows : HasRows ψ φ k F)
    (hpar : ψ (-1) * φ (-1) = (-1) ^ k) (n : ℕ) :
    (qExpansion 1 F).coeff n =
      if n = 0 then ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ))
      else 2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k) *
        ∑ x ∈ n.divisorsAntidiagonal,
          ψ x.1 * 𝓕 ⇑(φ⁻¹) (-(x.2 : ZMod v)) * (x.2 : ℂ) ^ (k - 1) := by
  set K : ℂ := 2 * (-2 * π * I) ^ k / ((k - 1).factorial * v ^ k)
  set a : ℕ → ℂ := fun n ↦ ∑ x ∈ n.divisorsAntidiagonal,
    ψ x.1 * 𝓕 ⇑(φ⁻¹) (-(x.2 : ZMod v)) * (x.2 : ℂ) ^ (k - 1) with ha
  set b : ℕ → ℂ := fun n ↦ if n = 0 then ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ))
    else K * a n
  suffices h : ∀ τ : ℍ, HasSum (fun m ↦ b m • Function.Periodic.qParam 1 τ ^ m)
      (F τ) by
    exact
      (ModularFormClass.qExpansion_coeff_unique one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map N) h n).symm
  intro τ
  set q := cexp (2 * π * I * τ)
  have hq : Function.Periodic.qParam 1 τ = q := by
    simp [Function.Periodic.qParam, q]
  -- the double series over `(c, m)` converges absolutely
  set f : ℕ → ℕ → ℂ := fun c m ↦
    ψ c * 𝓕 ⇑(φ⁻¹) (-(m : ZMod v)) * (m : ℂ) ^ (k - 1) * q ^ (c * m) with hf
  have hr : ‖‖q‖‖ < 1 := by simpa using norm_exp_two_pi_I_lt_one τ
  have hfs : Summable fun p : ℕ+ × ℕ+ ↦ f p.1 p.2 := by
    refine ((summable_prod_mul_pow (k - 1) hr).mul_left
      (∑ j, ‖𝓕 ⇑(φ⁻¹) j‖)).of_norm_bounded fun p ↦ ?_
    simp only [hf, norm_mul, norm_pow, Complex.norm_natCast]
    have h1 := DirichletCharacter.norm_le_one ψ (p.1 : ℕ)
    have h2 : ‖𝓕 ⇑(φ⁻¹) (-(p.2 : ℕ))‖ ≤ ∑ j, ‖𝓕 ⇑(φ⁻¹) j‖ :=
      Finset.single_le_sum (f := fun j ↦ ‖𝓕 ⇑(φ⁻¹) j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ _)
    calc ‖ψ (p.1 : ℕ)‖ * ‖𝓕 ⇑(φ⁻¹) (-(p.2 : ℕ))‖ * ((p.2 : ℕ) : ℝ) ^ (k - 1) *
          ‖q‖ ^ ((p.1 : ℕ) * p.2)
        ≤ 1 * (∑ j, ‖𝓕 ⇑(φ⁻¹) j‖) * ((p.2 : ℕ) : ℝ) ^ (k - 1) * ‖q‖ ^ ((p.1 : ℕ) * p.2) := by
          gcongr
      _ = _ := by ring
  -- regroup by `n = c m`; each group carries `q ^ n`
  have hgroup (n : ℕ+) : ∑ x ∈ (n : ℕ).divisorsAntidiagonal, f x.1 x.2 = a n * q ^ (n : ℕ) := by
    rw [ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [hf]
    rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]
  have H := (hfs.hasSum.sum_divisorsAntidiagonal).mul_left K
  simp_rw [hgroup] at H
  have H' := (hasSum_pnat_iff (f := fun n : ℕ ↦ K * (a n * q ^ n))).mp H
  have hconst := hasSum_ite_eq 0 (ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ)))
  convert! H'.add hconst using 1
  · ext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [b, a, hq]
    · simp [b, hm, hq, mul_assoc]
  · rw [foldRows ψ φ hk F hrows hpar τ, ← hfs.tsum_prod]
    simp only [Nat.divisorsAntidiagonal_zero, Finset.sum_empty, pow_zero, mul_one, mul_zero,
      add_zero, f, q, a]
    ring

/-- The Fourier expansion of a modular form given by the ordered character
Eisenstein row sum at weight two, with primitive second character. -/
theorem qExpansion_weightTwoRows_coeff (f : ModularForm (Gamma1 N) 2)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive)
    (hrows : ∀ z : ℍ, f z = ∑' c : ℤ, ψ c * ∑' d : ℤ,
        φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(2 : ℤ)) ∧
      Summable fun c : ℤ ↦ ψ c * ∑' d : ℤ,
        φ⁻¹ d * (((v * c : ℤ) : ℂ) * z + d) ^ (-(2 : ℤ))) (n : ℕ) :
    (qExpansion 1 f).coeff n =
      if n = 0 then ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(2 : ℤ))
      else 2 * (-2 * π * I) ^ 2 / ((2 - 1).factorial * (v : ℂ) ^ 2) *
        gaussSum φ⁻¹ stdAddChar * DirichletCharacter.twistedDivisorSum 1 ψ φ n := by
  rw [rows_coeff ψ φ (k := 2) (by decide) f hrows (by simpa using hpar)]
  split_ifs with h
  · rfl
  have hinv : (φ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hφ
  rw [DirichletCharacter.twistedDivisorSum_apply,
    ← Nat.sum_divisorsAntidiagonal' (f := fun a b : ℕ ↦ ψ a * φ b * (b : ℂ) ^ (1 : ℕ)),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hinv.fourierTransform_eq_inv_mul_gaussSum, inv_inv, neg_neg]
  ring

end WeightTwoCusps.Eisenstein
