module

public import Dimension.Character.Formula
public import Dimension.Character.Space
public import TauCeti.NumberTheory.ModularForms.CharacterDecomp
public import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import Mathlib.Tactic

/-! # The dual-weight contribution to Riemann–Roch -/

@[expose] public section
open scoped MatrixGroups
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem modFormCharSpace_weight_zero_principal :
    modFormCharSpace 0 (1 : (ZMod N)ˣ →* ℂˣ) = ⊤ := by
  have := ModularForm.finiteDimensional_weight_zero (𝒢 := (Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
  apply Submodule.eq_top_of_finrank_eq
  rw [(TauCeti.modFormCharSpaceOneEquiv N 0).finrank_eq, ModularForm.finrank_weight_zero,
    ModularForm.finrank_weight_zero]

open Classical in
theorem finrank_modFormCharSpace_weight_zero (α : (ZMod N)ˣ →* ℂˣ) :
    Module.finrank ℂ (modFormCharSpace 0 α) = if α = 1 then 1 else 0 := by
  split_ifs with h
  · subst α
    rw [(TauCeti.modFormCharSpaceOneEquiv N 0).finrank_eq, ModularForm.finrank_weight_zero]
  · have hd : Disjoint (modFormCharSpace 0 α) (modFormCharSpace 0 1) :=
      (iSupIndep_modFormCharSpace 0).pairwiseDisjoint h
    rw [modFormCharSpace_weight_zero_principal, disjoint_top] at hd
    rw [hd, finrank_bot]

/-- Holomorphic modular forms of weight `2-k` and inverse character, the dual space
appearing in the dimension formula for cusp forms. -/
noncomputable abbrev dualWeightSpace (k : ℕ) (χ : DirichletCharacter ℂ N) :=
  modFormCharSpace (2 - (k : ℤ)) χ.toUnitHom⁻¹

/-- The exceptional constant in the divisor formula is the dimension of the actual
dual-weight modular-form space for every level, weight at least two, and character. -/
theorem finrank_dualWeightSpace (k : ℕ) (hk : 2 ≤ k) (K : CharacterKernel χ) :
    Module.finrank ℂ (dualWeightSpace k χ) =
      if k = 2 ∧ trivialOnReductionKernel K.contains 1 then 1 else 0 := by
  classical
  by_cases he : k = 2
  · subst k
    have hone : trivialOnReductionKernel K.contains 1 = true ↔ χ = 1 := by
      rw [trivialOnReductionKernel_iff K (one_dvd _), Nat.dvd_one,
        DirichletCharacter.eq_one_iff_conductor_eq_one]
    have h1 : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by ext u; simp
    have ha : χ.toUnitHom = 1 ↔ χ = 1 := by
      rw [← h1, DirichletCharacter.toUnitHom_inj]
    change Module.finrank ℂ (modFormCharSpace 0 χ.toUnitHom⁻¹) = _
    rw [finrank_modFormCharSpace_weight_zero χ.toUnitHom⁻¹]
    simp only [inv_eq_one, ha, hone, true_and]
  · have := ModularForm.subsingleton_of_neg_weight
      (𝒢 := (Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
      (show 2 - (k : ℤ) < 0 by omega)
    simp [he, dualWeightSpace, Module.finrank_zero_of_subsingleton]

end WeightTwoCusps.CharacterDimension
