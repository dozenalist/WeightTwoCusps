module

public import Eisenstein.ModularForm

/-! # The exceptional trivial pair in weight two -/

public noncomputable section

namespace WeightTwoCusps.Eisenstein

open UpperHalfPlane TauCeti TauCeti.EisensteinSeries
open Function

variable {u v : ℕ} [NeZero u] [NeZero v]

/-- Dilation of the Fourier series is evaluation at `tz` on the upper half-plane. -/
theorem series_dilate_apply (k : ℕ+) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (t : ℕ+) (hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ)) (z : ℍ) :
    series k ψ φ t hpar z = series k ψ φ 1 hpar (scaleGL (t : ℕ) • z) := by
  apply (hasSum_series k ψ φ t hpar z).unique
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ t.ne_zero) ?_).mp ?_
  · intro n hn
    have h : ¬ (t : ℕ) ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [fourierCoeff_of_not_dvd k ψ φ h]
  · refine (hasSum_series k ψ φ 1 hpar (scaleGL (t : ℕ) • z)).congr_fun fun n ↦ ?_
    rw [qParam_one_scaleGL_smul, ← pow_mul]
    by_cases hn : n = 0
    · simp [hn]
    · simp [Function.comp_apply, fourierCoeff, hn]

/-- The modulus-one character on either divisor. -/
abbrev levelOneCharacter := (1 : DirichletCharacter ℂ 1)

theorem levelOne_parity_two :
    levelOneCharacter (-1) * levelOneCharacter (-1) = (-1 : ℂ) ^ (2 : ℕ) := by
  rw [MulChar.one_apply isUnit_one.neg]
  norm_num

/-- The first-coefficient normalization of the trivial pair in weight two is `-E₂/24`. -/
theorem series_two_trivial (z : ℍ) :
    series 2 levelOneCharacter levelOneCharacter 1 levelOne_parity_two z =
      (-1 / 24 : ℂ) * _root_.EisensteinSeries.E2 z := by
  apply (hasSum_series 2 levelOneCharacter levelOneCharacter 1 levelOne_parity_two z).unique
  refine ((_root_.EisensteinSeries.hasSum_qExpansion_E2 (z := z)).mul_left (-1 / 24)).congr_fun
    fun n ↦ ?_
  by_cases hn : n = 0
  · norm_num [hn, fourierCoeff, constantTerm, eq_ratCast]
  · simp [fourierCoeff, hn, Function.Periodic.qParam, smul_eq_mul]
    ring

/-- The exceptional modular generator in first-coefficient normalization. -/
theorem series_two_sub_dilate (t : ℕ+) (z : ℍ) :
    series 2 levelOneCharacter levelOneCharacter 1 levelOne_parity_two z -
      (t : ℕ) * series 2 levelOneCharacter levelOneCharacter t levelOne_parity_two z =
      (-1 / 24 : ℂ) * correctedE2 (t : ℕ) z := by
  rw [series_dilate_apply 2 levelOneCharacter levelOneCharacter t levelOne_parity_two,
    series_two_trivial, series_two_trivial, correctedE2_apply]
  ring

end WeightTwoCusps.Eisenstein
