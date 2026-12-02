/-
Adapted from the even and odd proofs of
ModularForm.exists_linearIndependent_gamma1_dimFormula_le_card in
anthropics/fermats-last-theorem, revision 6e837e75355538c7f80bab5b956861e86c4eacc2.
Copyright (c) 2026 Anthropic, PBC. Released under the Apache 2.0 license.
See Dimension/FLT/LICENSE and Dimension/FLT/NOTICE.
-/
module

public import Dimension.Character.LowerBoundPlaces
public import Dimension.Gamma_1.ProjectiveIndex
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import Mathlib.Tactic

/-! # Lifting a Riemann–Roch basis to the independent family at Γ₁(N)

A section is represented by its Laurent expansion multiplied by a fixed
nonzero series of weight k. It suffices to lift individual sections to
modular forms. Linearity of the Fourier expansion then transfers linear
independence. Riemann–Roch supplies the required lower bound directly.
-/

@[expose] public noncomputable section

open AlgebraicCurve CongruenceSubgroup ModularGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.CharacterDimension

private def powerSeriesToLaurent : PowerSeries ℂ →ₗ[ℂ] LaurentSeries ℂ where
  toFun := HahnSeries.ofPowerSeries ℤ ℂ
  map_add' := map_add _
  map_smul' a p := by
    rw [RingHom.id_apply, PowerSeries.smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul]

/-- A lift of each section after a common nonzero Fourier factor preserves
the independence of any family of sections. -/
theorem linearIndependent_of_laurent_sections {N : ℕ} [NeZero N] {k : ℤ}
    {F : Type*} [Field F] [Algebra ℂ F] (ι : F →ₐ[ℂ] LaurentSeries ℂ)
    {I : Type*} {b : I → F} (hb : LinearIndependent ℂ b)
    (A : LaurentSeries ℂ) (hA : A ≠ 0) (f : I → ModularForm (Gamma1 N) k)
    (hf : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 (f i)) = ι (b i) * A) :
    LinearIndependent ℂ f := by
  let Q := powerSeriesToLaurent.comp
    (TauCeti.ModularForm.qExpansionLinearMap one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) k)
  let L : F →ₗ[ℂ] LaurentSeries ℂ :=
    { toFun := fun x ↦ ι x * A
      map_add' := fun x y ↦ by rw [map_add, add_mul]
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, map_mul, ι.commutes, mul_assoc,
          ← HahnSeries.C_mul_eq_smul, LaurentSeries.algebraMap_apply] }
  have hinj : Function.Injective L := fun x y h ↦ ι.injective (mul_right_cancel₀ hA h)
  have hcomp : Q ∘ f = L ∘ b := by
    funext i
    simp only [Q, LinearMap.comp_apply, Function.comp_apply,
      TauCeti.ModularForm.qExpansionLinearMap_apply, L, powerSeriesToLaurent, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact hf i
  apply LinearIndependent.of_comp Q
  rw [hcomp]
  exact hb.map' L (LinearMap.ker_eq_bot.mpr hinj)

/-- The Laurent-series lifting and degree conditions imply the Γ₁ lower
bound in exactly the form consumed by character descent. -/
theorem exists_gamma1_family_of_laurent_sections {N k : ℕ} [NeZero N] (hk : 1 ≤ k)
    {F : Type*} [Field F] [Algebra ℂ F] (hF : TauCeti.IsFunctionField ℂ F)
    (ι : F →ₐ[ℂ] LaurentSeries ℂ) (D : Divisor ℂ F) (A : LaurentSeries ℂ) (hA : A ≠ 0)
    (hlift : ∀ b : LSpace D, ∃ f : ModularForm (Gamma1 N) (k : ℤ),
      HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 f) = ι b.val * A)
    (hdeg : 12 * D.degree = (k : ℤ) * gamma1ProjectiveIndex N)
    (hg : 12 * (TauCeti.genus ℂ F : ℤ) +
      6 * (Nat.card (DoubleCoset.Quotient (Gamma1 N : Set SL(2, ℤ))
        (projectiveClosure (Subgroup.zpowers T) : Set SL(2, ℤ))) : ℤ) =
        12 + (gamma1ProjectiveIndex N : ℤ)) :
    ∃ (d : ℕ) (f : Fin d → ModularForm (Gamma1 N) (k : ℤ)), LinearIndependent ℂ f ∧
      (k - 1) * (Gamma1 N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))).index +
        6 * Nat.card (DoubleCoset.Quotient (Gamma1 N : Set SL(2, ℤ))
          ((Subgroup.zpowers T ⊔ Subgroup.zpowers (-1) : Subgroup SL(2, ℤ)) : Set SL(2, ℤ))) ≤
        12 * d := by
  classical
  have : FiniteDimensional ℂ (LSpace D) := by
    rw [← riemannRochSpace_toFunctionFieldDivisor]
    exact TauCeti.finiteDimensional_riemannRochSpace hF _
  let b := Module.finBasis ℂ (LSpace D)
  choose f hf using fun i ↦ hlift (b i)
  refine ⟨ell D, f, ?_, ?_⟩
  · apply linearIndependent_of_laurent_sections ι (b.linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (LSpace D).subtype_injective)) A hA f hf
  · change (k - 1) * gamma1ProjectiveIndex N + 6 * _ ≤ 12 * ell D
    have hrr := TauCeti.Divisor.degree_add_one_sub_genus_le_dim hF (toFunctionFieldDivisor D)
    rw [degree_toFunctionFieldDivisor, TauCeti.Divisor.dim_def,
      riemannRochSpace_toFunctionFieldDivisor] at hrr
    change D.degree + 1 - (TauCeti.genus ℂ F : ℤ) ≤ (ell D : ℤ) at hrr
    zify [hk]
    nlinarith

end WeightTwoCusps.CharacterDimension
