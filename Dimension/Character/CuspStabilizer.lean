module

public import Dimension.Character.JetBound
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.CuspWidth
import Mathlib.Tactic

/-! # The parabolic character and Fourier coefficients at an arbitrary cusp -/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {k : ℤ} {χ : DirichletCharacter ℂ N}

theorem coefficientRow_translate_pow (f : CuspForm (Gamma1 N) k) (i : ℕ)
    (γ : SL(2, ℤ)) (w : ℕ) :
    coefficientRow f i (γ * ModularGroup.T ^ w) = (jetRoot N ^ i) ^ w * coefficientRow f i γ := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ, ← mul_assoc, coefficientRow_translate, ih, pow_succ]
    ring

/-- The Fourier coefficient in the common period can be nonzero only in the
translation eigenspace specified by the lower-right entry of the stabilizer. -/
theorem character_eq_of_coefficientRow_ne_zero (f : cuspFormsWithCharacter k χ)
    (γ : SL(2, ℤ)) (w i : ℕ) (hw : γ * ModularGroup.T ^ w * γ⁻¹ ∈ Gamma0 N)
    (hi : coefficientRow f.val i γ ≠ 0) :
    χ (Gamma0Map N ⟨_, hw⟩) = (jetRoot N ^ i) ^ w := by
  let δ : Gamma0 N := ⟨_, hw⟩
  have he : (δ : SL(2, ℤ)) * γ = γ * ModularGroup.T ^ w := inv_mul_cancel_right _ _
  have h := coefficientRow_left f i δ γ
  rw [he, coefficientRow_translate_pow] at h
  exact mul_right_cancel₀ hi h.symm

/-- The character multiplier at the primitive positive translation of `γ ∞`.
This applies to arbitrary integral representatives, including the cusp at infinity. -/
theorem cuspMultiplier_eq_of_coefficientRow_ne_zero (f : cuspFormsWithCharacter k χ)
    (γ : SL(2, ℤ)) (i : ℕ) (hi : coefficientRow f.val i γ ≠ 0) :
    let w := N / Nat.gcd N ((γ 1 0).natAbs ^ 2)
    χ (1 + (w : ZMod N) * (γ 0 0 : ℤ) * (γ 1 0 : ℤ)) = (jetRoot N ^ i) ^ w := by
  let w := N / Nat.gcd N ((γ 1 0).natAbs ^ 2)
  have hw := (TauCeti.conj_T_zpow_mem_Gamma0_iff_width_dvd N γ (w : ℤ)).mpr (dvd_refl _)
  rw [zpow_natCast] at hw
  have h := character_eq_of_coefficientRow_ne_zero f γ w i hw hi
  have hmat := γ.coe_conj_T_zpow (w : ℤ)
  rw [zpow_natCast] at hmat
  rw [Gamma0Map_apply] at h
  change χ (((γ * ModularGroup.T ^ w * γ⁻¹) 1 1 : ℤ) : ZMod N) = _ at h
  rw [hmat] at h
  change χ ((1 + (w : ℤ) * γ 0 0 * γ 1 0 : ℤ) : ZMod N) = _ at h
  simpa only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast] using h

end WeightTwoCusps.CharacterDimension
