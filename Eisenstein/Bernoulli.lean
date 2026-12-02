module

public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.ZetaValues

/-! # The constant row of the character Eisenstein lattice sum

Fourier inversion on the residue classes and the Fourier series of a Bernoulli
polynomial turn the infinite constant row into a finite generalized Bernoulli number.
-/

public noncomputable section

namespace WeightTwoCusps.Eisenstein

open Complex DirichletCharacter ZMod
open scoped Real

variable {v k : ℕ} [NeZero v] {φ : DirichletCharacter ℂ v}

@[expose] def residueFraction (a : ZMod v) : ℚ :=
  ((if a = 0 then v else a.val : ℕ) : ℚ) / v

private lemma bernoulliFourier (hk : 2 ≤ k) (a : ZMod v) :
    HasSum (fun d : ℤ ↦ ((d : ℂ) ^ k)⁻¹ * stdAddChar ((d : ZMod v) * a))
      (-(2 * π * I) ^ k / k.factorial *
        (((Polynomial.bernoulli k).eval (residueFraction a) : ℚ) : ℂ)) := by
  let r := if a = 0 then v else a.val
  have hr : r ≤ v := by dsimp [r]; split <;> simp [(ZMod.val_lt a).le]
  have hv : (0 : ℝ) < v := Nat.cast_pos.mpr (NeZero.pos v)
  have hx : (r / (v : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hv).mpr (by exact_mod_cast hr)⟩
  have ha : (r : ZMod v) = a := by dsimp [r]; split <;> simp_all
  have hc : ((r / (v : ℝ) : ℝ) : UnitAddCircle) = ZMod.toAddCircle a := by
    rw [← ZMod.toAddCircle_natCast, ha]
  convert (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun hk hx) using 1
  · funext d
    rw [one_div, hc, fourier_apply, ← map_zsmul, zsmul_eq_mul]
    rfl
  · congr 1
    rw [bernoulliFun]
    have hcast : (r / (v : ℝ)) = algebraMap ℚ ℝ (residueFraction a) := by
      change (r : ℝ) / v = algebraMap ℚ ℝ ((r : ℚ) / v)
      simp only [map_div₀, map_natCast]
    rw [hcast, Polynomial.eval_map_apply]
    norm_cast

/-- The constant row for an arbitrary periodic lattice weight, including an
imprimitive product of characters. After removing the universal period factor
the right hand side is a finite sum in the field of the character values and
the v-th roots of unity. -/
theorem periodicConstantRow (hk : 2 ≤ k) (W : ZMod v → ℂ) :
    ∑' n : ℤ, W n * (n : ℂ) ^ (-(k : ℤ)) =
      (-(2 * π * I) ^ k / k.factorial) *
        ((v : ℂ)⁻¹ * ∑ a : ZMod v, ZMod.dft W a *
          (((Polynomial.bernoulli k).eval (residueFraction a) : ℚ) : ℂ)) := by
  let F := ZMod.dft W
  have hinv (n : ZMod v) :
      (v : ℂ)⁻¹ * ∑ a : ZMod v, stdAddChar (n * a) * F a = W n := by
    simpa only [ZMod.invDFT_apply, smul_eq_mul, mul_comm n, F] using
      congrFun (ZMod.dft.symm_apply_apply W) n
  have hs := (hasSum_sum (s := Finset.univ) (fun a _ ↦
    (bernoulliFourier hk a).mul_left (F a))).mul_left (v : ℂ)⁻¹
  have ht (n : ℤ) :
      (v : ℂ)⁻¹ * (∑ a : ZMod v, F a * (((n : ℂ) ^ k)⁻¹ * stdAddChar ((n : ZMod v) * a))) =
        W n * (n : ℂ) ^ (-(k : ℤ)) := by
    rw [← hinv, zpow_neg, zpow_natCast, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have h := hs.tsum_eq
  simp_rw [ht] at h
  let c : ℂ := -(2 * π * I) ^ k / k.factorial
  let B (a : ZMod v) : ℂ := ((Polynomial.bernoulli k).eval (residueFraction a) : ℚ)
  rw [h]
  change (v : ℂ)⁻¹ * (∑ a, F a * (c * B a)) = c * ((v : ℂ)⁻¹ * ∑ a, F a * B a)
  simp_rw [show ∀ a, F a * (c * B a) = c * (F a * B a) from fun _ ↦ mul_left_comm ..]
  rw [← Finset.mul_sum, mul_left_comm]

private lemma inverseCharacterFourier (hφ : φ.IsPrimitive) (d : ZMod v) :
    (∑ a : ZMod v, stdAddChar (d * a) * φ a) * gaussSum φ⁻¹ stdAddChar =
      (v : ℂ) * φ⁻¹ (-d) := by
  have hi : (φ⁻¹).IsPrimitive := by
    rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
      ← DirichletCharacter.isPrimitive_def]
  rw [← smul_eq_mul (v : ℂ), ← congrFun (ZMod.dft_dft (φ⁻¹ : DirichletCharacter ℂ v)) d,
    ZMod.dft_apply, Finset.sum_mul]
  apply Fintype.sum_equiv (Equiv.neg _) _ _ (fun a ↦ ?_)
  simp [hi.fourierTransform_eq_inv_mul_gaussSum, mul_comm d a, mul_assoc]

/-- Special value of the two-sided Dirichlet series in the constant row.
The generalized Bernoulli number uses representatives `1,…,v`, including
the endpoint `1` for the zero class. -/
theorem constantRow_eq_bernoulli (hk : 2 ≤ k) (hφ : φ.IsPrimitive) :
    ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ)) =
      (-2 * π * I) ^ k / ((k - 1).factorial * (v : ℂ) ^ k) *
        gaussSum φ⁻¹ stdAddChar * (-φ.generalizedBernoulli k / k) := by
  let B (a : ZMod v) : ℂ := ((Polynomial.bernoulli k).eval (residueFraction a) : ℚ)
  let G := gaussSum φ⁻¹ stdAddChar
  have h := (hasSum_sum (s := Finset.univ) (fun a _ ↦
    (bernoulliFourier hk a).mul_left (φ a))).mul_right G
  have hterm (d : ℤ) :
      (∑ a : ZMod v, φ a * (((d : ℂ) ^ k)⁻¹ * stdAddChar ((d : ZMod v) * a))) * G =
        (v : ℂ) * (φ⁻¹ (-d : ℤ) * ((d : ℂ) ^ k)⁻¹) := by
    calc
      _ = ((∑ a : ZMod v, stdAddChar ((d : ZMod v) * a) * φ a) * G) * ((d : ℂ) ^ k)⁻¹ := by
        simp only [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ = _ := by rw [inverseCharacterFourier hφ]; push_cast; ring
  have hsum := h.tsum_eq
  simp_rw [hterm, tsum_mul_left] at hsum
  have hneg : ∑' d : ℤ, φ⁻¹ (-d : ℤ) * ((d : ℂ) ^ k)⁻¹ =
      (-1 : ℂ) ^ k * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(k : ℤ)) := by
    nth_rw 1 [← tsum_comp_neg]
    rw [← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    rw [neg_neg, Int.cast_neg, show -(d : ℂ) = (-1 : ℂ) * d by ring, mul_pow,
      mul_inv, ← inv_pow, inv_neg, inv_one, zpow_neg, zpow_natCast]
    ring
  rw [hneg] at hsum
  change _ = (∑ a : ZMod v, φ a * (-(2 * π * I) ^ k / k.factorial * B a)) * G at hsum
  simp_rw [show ∀ a : ZMod v, φ a * (-(2 * π * I) ^ k / k.factorial * B a) =
    (-(2 * π * I) ^ k / k.factorial) * (φ a * B a) from fun _ ↦ by ring,
    ← Finset.mul_sum] at hsum
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hb : φ.generalizedBernoulli (l + 1) =
      (v : ℂ) ^ l * ∑ a : ZMod v, φ a * B a := by
    simp [DirichletCharacter.generalizedBernoulli_def, B, residueFraction, eq_ratCast]
  rw [hb, Nat.succ_sub_one, pow_succ (v : ℂ)]
  rw [Nat.factorial_succ, Nat.cast_mul] at hsum
  have hl : ((l + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
  have hf : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [show (-2 * π * I : ℂ) = -1 * (2 * π * I) by ring, mul_pow]
  change _ = _ * G * _
  rcases neg_one_pow_eq_or ℂ l.succ with hs | hs <;> rw [hs] at hsum ⊢ <;>
    field_simp [hv, hl, hf] at hsum ⊢ <;>
    first | linear_combination hsum | linear_combination -hsum

end WeightTwoCusps.Eisenstein
