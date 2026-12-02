module

public import Dimension.Character.Space
public import Dimension.Gamma_1.CuspModel
public import Dimension.GroupTheory.HomTransport
public import TauCeti.NumberTheory.ModularForms.Norm.Cusps

/-! # Vanishing in small weight from the cusp contribution to the valence formula -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open UpperHalfPlane CongruenceSubgroup TauCeti

namespace WeightTwoCusps.Eisenstein

/-- A nonzero cusp form vanishes at every strict cusp translation orbit. -/
theorem order_pos_at_cusp {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm Γ k) (hf : (⇑f : ℍ → ℂ) ≠ 0)
    (c : ModularForm.CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) :
    0 < ModularForm.orderAtCuspTranslationOrbit f c := by
  have hw : (0 : ℝ) < ModularForm.cuspTranslationOrbitWidth c := by
    exact_mod_cast ModularForm.cuspTranslationOrbitWidth_pos c
  have hp := ModularForm.periodic_quotientFunc_out f c
  have hh := TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc f c.out
  have hb := TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc f c.out
  have ha := analyticAt_cuspFunction_zero hw hp hh hb
  have hn := mt (qExpansion_eq_zero_iff hw hp hh hb).mp
    (TauCeti.SlashInvariantForm.quotientFunc_ne_zero hf c.out)
  have hzero (q : 𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) :
      IsZeroAtImInfty (SlashInvariantForm.quotientFunc f q) := by
    induction q using Quotient.inductionOn with
    | h x =>
      obtain ⟨_, γ, rfl⟩ := x
      simpa only [SlashInvariantForm.quotientFunc_mk, ← map_inv,
        ← TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← _root_.ModularForm.SL_slash]
        using CuspFormClass.zero_at_infty_slash f γ⁻¹
  have he := ModularForm.orderAtCuspTranslationOrbit_mk f c.out
  have hw' := ModularForm.cuspTranslationOrbitWidth_mk c.out
  rw [Quotient.out_eq] at he hw'
  rw [he, ← hw']
  apply (TauCeti.qExpansionOrderAtCusp_pos_iff ha ?_).mpr
  · rw [cuspFunction_apply_zero hw ha hp]
    exact (hzero c.out).valueAtInfty_eq_zero
  · rwa [← TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction ha, ne_eq,
      PowerSeries.order_eq_top]

/-- Each strict cusp orbit contributes at least one to the valence of a
nonzero cusp form. The index here is the full integral matrix group index. -/
theorem cusp_mass_le_weight_index {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f : CuspForm Γ k) (hf : (⇑f : ℍ → ℂ) ≠ 0) :
    12 * (Nat.card (ModularForm.CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) : ℚ) ≤
      (k : ℚ) * Γ.index := by
  classical
  let G : Subgroup (GL (Fin 2) ℝ) := Γ
  have hcard : Nat.card (𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ) = Γ.index := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
      MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
      Subgroup.relIndex_top_right]
  have hinterior := finsum_nonneg (ModularForm.weightedOrderOfVanishingOnSubgroupOrbit_nonneg f)
  have htotal := ModularForm.valence_formula_finiteIndex f hf
  rw [hcard] at htotal
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun _ ↦ (1 : ℚ))
    (g := fun c ↦ (ModularForm.orderAtCuspTranslationOrbit f c : ℚ))
    (fun c _ ↦ by exact_mod_cast (show 1 ≤ ModularForm.orderAtCuspTranslationOrbit f c from
      order_pos_at_cusp f hf c))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card] at hsum
  linarith

/-- Passing from integral matrices to their real image preserves the strict
translation orbits. -/
theorem translation_orbit_card (Γ : Subgroup SL(2, ℤ)) :
    Nat.card (ModularForm.CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers ModularGroup.T) (SL(2, ℤ) ⧸ Γ)) := by
  let f : SL(2, ℤ) →* 𝒮ℒ := (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict
  let H := (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ
  have hH : H.comap f = Γ := by
    change (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)).comap
      (Matrix.SpecialLinearGroup.mapGL ℝ) = Γ
    exact Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective _
  have h := card_comap_cyclic_orbits f (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict_surjective
    H ModularGroup.T
  rw [hH] at h
  have hT : f ModularGroup.T = ModularForm.TSL := by
    apply Subtype.ext
    simpa only [f, MonoidHom.coe_rangeRestrict, zpow_one,
      TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
      using (ModularForm.coe_TSL_zpow 1).symm
  rw [hT] at h
  exact h.symm

/-- The strict translation orbits for the real image of `Γ₁(N)` are counted
by the totient convolution on the integral cosets. -/
theorem gamma1_translation_orbit_card (N : ℕ) [NeZero N] :
    Nat.card (ModularForm.CuspTranslationOrbit (Gamma1 N : Subgroup (GL (Fin 2) ℝ))) =
      gamma1CuspSum N :=
  (translation_orbit_card _).trans (rawGamma1Cusps_card N)

/-- Every nonzero cusp form has positive order at each strict translation
orbit. If their contribution alone exceeds the total valence, every
character eigenspace vanishes. -/
theorem finrank_zero_of_cusp_mass {N : ℕ} [NeZero N] {k : ℤ} (χ : DirichletCharacter ℂ N)
    (h : (k : ℚ) * ((N : ℚ) ^ 2 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℚ) ^ 2)) <
      12 * (gamma1CuspSum N : ℚ)) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = 0 := by
  apply finrank_zero_iff_forall_zero.mpr
  intro f
  apply Subtype.ext
  apply DFunLike.coe_injective
  by_contra hf
  have hle := cusp_mass_le_weight_index f.val hf
  rw [gamma1_translation_orbit_card, CongruenceIndex.index_Gamma1_eq_prime_product] at hle
  exact h.not_ge hle

end WeightTwoCusps.Eisenstein

/-- Test the cusp contribution to the valence formula by exact arithmetic. -/
macro "eisenstein_cusp_mass" : tactic =>
  `(tactic| exact WeightTwoCusps.Eisenstein.finrank_zero_of_cusp_mass _ (by decide +kernel))
