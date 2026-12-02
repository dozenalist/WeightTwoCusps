module

public import Eisenstein.TorsionCharacterRows
public import Eisenstein.WeightTwoRowExpansion
public import Eisenstein.FactorDilation

/-! # The ordinary weight-two character Eisenstein factor in PARI normalization

Dividing the regularized character form by its first Fourier coefficient gives
the divisor-sum normalization. The constant term uses the same Gauss sum as
the positive coefficients, via the Bernoulli formula for the horizontal row.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open UpperHalfPlane DirichletCharacter Complex ZMod
open scoped Real

variable {N u v : ℕ} [NeZero N] [NeZero u] [NeZero v]
variable (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (huv : u * v ∣ N)

/-- The first Fourier coefficient of the unnormalized weight-two form. -/
def torsionWeightTwoScale : ℂ :=
  2 * (-2 * π * Complex.I) ^ 2 / (((2 - 1 : ℕ).factorial : ℂ) * (v : ℂ) ^ 2) *
    gaussSum φ⁻¹ stdAddChar

private theorem torsionWeightTwoScale_ne_zero (hφ : φ.IsPrimitive) :
    torsionWeightTwoScale φ ≠ 0 := by
  have hi : (φ⁻¹).IsPrimitive := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  have hg : gaussSum φ⁻¹ stdAddChar ≠ 0 := by
    intro h
    have H := gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive hi (isPrimitive_stdAddChar v)
    rw [h, zero_mul, ZMod.card] at H
    exact Nat.cast_ne_zero.mpr (NeZero.ne v) H.symm
  simp [torsionWeightTwoScale, hg, Real.pi_ne_zero, NeZero.ne v]

/-- The normalized form with the two characters raised to the ambient level. -/
def normalizedTorsionWeightTwo : modFormCharSpace 2
    (ψ.changeLevel (dvd_of_mul_right_dvd huv) * φ.changeLevel (dvd_of_mul_left_dvd huv)).toUnitHom :=
  (torsionWeightTwoScale φ)⁻¹ • ⟨charTorsionWeightTwo ψ φ huv,
    charTorsionWeightTwo_mem_modFormCharSpace ψ φ huv⟩

private theorem normalize_torsionWeightTwo_constant (hφ : φ.IsPrimitive) :
    (torsionWeightTwoScale φ)⁻¹ * (ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(2 : ℤ))) =
      constantTerm 2 ψ φ := by
  have hrow := constantRow_eq_bernoulli (k := 2) (by decide) hφ
  norm_num only [Nat.cast_ofNat] at hrow
  rw [hrow]
  have hs := torsionWeightTwoScale_ne_zero φ hφ
  by_cases hu : u = 1
  · subst u
    rw [show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]
    simp only [constantTerm, ite_true, show ((2 : ℕ+) : ℕ) ≠ 1 by decide,
      false_and, ite_false, add_zero, one_mul]
    apply (eq_div_iff (by norm_num : (2 * (((2 : ℕ+) : ℕ) : ℂ)) ≠ 0)).mpr
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff hs]
    unfold torsionWeightTwoScale
    push_cast
    ring
  · simp [constantTerm, ψ.map_zero' hu, hu]

theorem qExpansion_normalizedTorsionWeightTwo_coeff (hne : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) (n : ℕ) :
    (qExpansion 1 (normalizedTorsionWeightTwo ψ φ huv).val).coeff n =
      fourierCoeff 2 ψ φ 1 n := by
  have hcoeff : (qExpansion 1 (charTorsionWeightTwo ψ φ huv)).coeff n =
      if n = 0 then ψ 0 * ∑' d : ℤ, φ⁻¹ d * (d : ℂ) ^ (-(2 : ℤ))
      else torsionWeightTwoScale φ * twistedDivisorSum 1 ψ φ n :=
    qExpansion_weightTwoRows_coeff ψ φ (charTorsionWeightTwo ψ φ huv) hpar hφ
      (charTorsionWeightTwo_apply_eq_rows ψ φ huv hne) n
  rw [normalizedTorsionWeightTwo, Submodule.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, smul_eq_mul]
  change (torsionWeightTwoScale φ)⁻¹ * (qExpansion 1 (charTorsionWeightTwo ψ φ huv)).coeff n = _
  rw [hcoeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [ite_true, fourierCoeff_zero] using normalize_torsionWeightTwo_constant ψ φ hφ
  · simp [hn, fourierCoeff, torsionWeightTwoScale_ne_zero φ hφ]

private theorem principal_level_one (χ : DirichletCharacter ℂ 1) : χ = 1 := by
  apply DFunLike.ext
  intro x
  rw [Subsingleton.elim x 1, map_one, map_one]

private theorem nontrivialPair_not_corrected (hne : ψ ≠ 1 ∨ φ ≠ 1) :
    ¬ (((2 : ℕ+) : ℕ) = 2 ∧ v = 1 ∧ u = 1) := by
  rintro ⟨_, rfl, rfl⟩
  exact hne.elim (fun h ↦ h (principal_level_one ψ)) (fun h ↦ h (principal_level_one φ))

/-- The normalized weight-two form realizes the ordinary GP factor. -/
theorem normalizedTorsionWeightTwo_eq_productFactor (hne : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) :
    ((normalizedTorsionWeightTwo ψ φ huv).val : ℍ → ℂ) = productFactor 2 φ ψ 1 := by
  have hp : ψ (-1) * φ (-1) = (-1 : ℂ) ^ ((2 : ℕ+) : ℕ) := by simpa using hpar
  simp only [productFactor, ite_eq_right (nontrivialPair_not_corrected ψ φ hne), dite_eq_left hp]
  funext z
  have hs := ModularForm.hasSum_qExpansion (normalizedTorsionWeightTwo ψ φ huv).val one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) z
  simp_rw [qExpansion_normalizedTorsionWeightTwo_coeff ψ φ huv hne hpar hφ] at hs
  exact hs.unique (hasSum_series 2 ψ φ 1 hp z)

/-- Every admissible dilation realizes the corresponding ordinary PARI factor. -/
theorem dilated_normalizedTorsionWeightTwo_eq_productFactor {M : ℕ} (t : ℕ+)
    (hM : (t : ℕ) * N ∣ M) (hne : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) :
    ((dilatedCharacterForm t hM (normalizedTorsionWeightTwo ψ φ huv)).val : ℍ → ℂ) =
      productFactor 2 φ ψ t :=
  dilatedCharacterForm_coe_productFactor 2 φ ψ (nontrivialPair_not_corrected ψ φ hne)
    (by simpa using hpar) _ (normalizedTorsionWeightTwo_eq_productFactor ψ φ huv hne hpar hφ) t hM

end WeightTwoCusps.Eisenstein
