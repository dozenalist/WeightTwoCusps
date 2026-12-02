module

public import Dimension.Character.CuspRemainder
import Mathlib.Tactic

/-! # The primitive cusp multiplier from a modular form's leading Fourier term -/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm Manifold
open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {k : ℤ} {χ : DirichletCharacter ℂ N}

private theorem analyticChart (f : ModularForm (Gamma1 N) k) (γ : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (N : ℝ) (⇑f ∣[k] γ)) 0 :=
  analyticAt_cuspFunction_zero (Nat.cast_pos.mpr (NeZero.pos N)) (gamma1_slash_periodic f γ)
    (f.holo'.slash k _) (ModularFormClass.bdd_at_infty_slash f γ)

private def modularCoefficient (f : ModularForm (Gamma1 N) k) (i : ℕ) (γ : SL(2, ℤ)) : ℂ :=
  (qExpansion (N : ℝ) (⇑f ∣[k] γ)).coeff i

private theorem modularCoefficient_translate (f : ModularForm (Gamma1 N) k) (i : ℕ) (γ : SL(2, ℤ)) :
    modularCoefficient f i (γ * ModularGroup.T) = jetRoot N ^ i * modularCoefficient f i γ := by
  have hw : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  symm
  refine TauCeti.UpperHalfPlane.qExpansion_coeff_unique hw
    (analyticChart f (γ * ModularGroup.T))
    (c := fun m ↦ jetRoot N ^ m * modularCoefficient f m γ) (fun τ ↦ ?_) i
  have hT : ((⇑f ∣[k] γ) ∣[k] ModularGroup.T) τ = (⇑f ∣[k] γ) ((1 : ℝ) +ᵥ τ) := by
    simpa using TauCeti.ModularForm.slash_T_zpow_apply k 1 (⇑f ∣[k] γ) τ
  have hq : Function.Periodic.qParam (N : ℝ) (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam (N : ℝ) τ * jetRoot N := by
    rw [UpperHalfPlane.coe_vadd]
    change Function.Periodic.qParam _ ((1 : ℂ) + (τ : ℂ)) = _
    rw [show 1 + (τ : ℂ) = (τ : ℂ) - (-1) by ring, TauCeti.Periodic.qParam_sub]
    simp [jetRoot]
  have h := UpperHalfPlane.hasSum_qExpansion hw (gamma1_slash_periodic f γ) (f.holo'.slash k _)
    (ModularFormClass.bdd_at_infty_slash f γ) ((1 : ℝ) +ᵥ τ)
  rw [SlashAction.slash_mul, hT]
  convert h using 1
  funext m
  simp only [modularCoefficient, hq, mul_pow, smul_eq_mul]
  ring

private theorem modularCoefficient_left (f : modFormCharSpace k χ.toUnitHom) (i : ℕ) (δ : Gamma0 N)
    (γ : SL(2, ℤ)) :
    modularCoefficient f.val i ((δ : SL(2, ℤ)) * γ) =
      χ (Gamma0Map N δ) * modularCoefficient f.val i γ := by
  have hf : (⇑f.val ∣[k] (δ : SL(2, ℤ))) = χ (Gamma0Map N δ) • ⇑f.val :=
    ((mem_modFormCharSpace_iff_nebentypus _ _ _).mp f.property) δ
  have hsm : ((χ (Gamma0Map N δ) • ⇑f.val) ∣[k] γ) = χ (Gamma0Map N δ) • (⇑f.val ∣[k] γ) := by
    change ((χ (Gamma0Map N δ) • ⇑f.val) ∣[k] mapGL ℝ γ) = χ (Gamma0Map N δ) • (⇑f.val ∣[k] mapGL ℝ γ)
    rw [ModularForm.smul_slash]
    simp
  rw [modularCoefficient, SlashAction.slash_mul, hf, hsm, qExpansion_smul (analyticChart _ _)]
  rfl


private theorem modularCoefficient_translate_pow (f : ModularForm (Gamma1 N) k) (i : ℕ)
    (γ : SL(2, ℤ)) (w : ℕ) :
    modularCoefficient f i (γ * ModularGroup.T ^ w) =
      (jetRoot N ^ i) ^ w * modularCoefficient f i γ := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ, ← mul_assoc, modularCoefficient_translate, ih, pow_succ]
    ring

/-- The character of the primitive translation is read off from any nonzero
Fourier coefficient at the principal width. -/
theorem primitiveMultiplier_eq_of_nonzero_coefficient (A : modFormCharSpace k χ.toUnitHom)
    (γ : SL(2, ℤ)) (r : ℕ) (hr : (qExpansion (N : ℝ) (⇑A.val ∣[k] γ)).coeff r ≠ 0) :
    jetRoot N ^ (cuspTranslationWidth N γ * r) = χ (Gamma0Map N (primitiveCuspTranslation N γ)) := by
  let δ := primitiveCuspTranslation N γ
  have he : (δ : SL(2, ℤ)) * γ = γ * ModularGroup.T ^ cuspTranslationWidth N γ := by
    change γ * ModularGroup.T ^ (cuspTranslationWidth N γ : ℤ) * γ⁻¹ * γ = _
    rw [zpow_natCast, inv_mul_cancel_right]
  have h := modularCoefficient_left A r δ γ
  rw [he, modularCoefficient_translate_pow] at h
  rw [Nat.mul_comm, pow_mul]
  exact mul_right_cancel₀ hr h

private theorem nonzero_qExpansion_slash (A : modFormCharSpace k χ.toUnitHom) (hA : A ≠ 0)
    (γ : SL(2, ℤ)) : qExpansion (N : ℝ) (⇑A.val ∣[k] γ) ≠ 0 := by
  intro hz
  have hslash : ⇑A.val ∣[k] γ = (0 : ℍ → ℂ) := by
    funext τ
    have h := UpperHalfPlane.hasSum_qExpansion (Nat.cast_pos.mpr (NeZero.pos N))
      (gamma1_slash_periodic A.val γ) (A.val.holo'.slash k _)
      (ModularFormClass.bdd_at_infty_slash A.val γ) τ
    rw [hz] at h
    simpa using h.tsum_eq.symm
  apply hA
  apply Subtype.ext
  apply DFunLike.coe_injective
  change (⇑A.val : ℍ → ℂ) = 0
  have hback : (⇑A.val ∣[k] γ) ∣[k] γ⁻¹ = ⇑A.val := by
    rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
  rw [← hback, hslash, SlashAction.zero_slash]

/-- In a nonzero modular eigenspace section, take the first nonzero coefficient at γ∞. -/
theorem primitiveMultiplier_eq_fourierOrder (A : modFormCharSpace k χ.toUnitHom) (hA : A ≠ 0)
    (γ : SL(2, ℤ)) : jetRoot N ^
      (cuspTranslationWidth N γ * (qExpansion (N : ℝ) (⇑A.val ∣[k] γ)).order.toNat) =
        χ (Gamma0Map N (primitiveCuspTranslation N γ)) :=
  primitiveMultiplier_eq_of_nonzero_coefficient A γ _
    (PowerSeries.coeff_order (nonzero_qExpansion_slash A hA γ))

end WeightTwoCusps.CharacterDimension
