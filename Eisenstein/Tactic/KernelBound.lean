module

public import Eisenstein.Tactic.KernelVanishing
public import WeightTwoCusps.Basis.Basic

/-! # Bounding a character dimension using the lifts of infinity -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open UpperHalfPlane CongruenceSubgroup ModularGroup TauCeti

namespace WeightTwoCusps.Eisenstein

open CharacterDimension

private abbrev realMatrix : SL(2, ℤ) →* 𝒮ℒ := (Matrix.SpecialLinearGroup.mapGL ℝ).rangeRestrict

private theorem real_mem {Γ : Subgroup SL(2, ℤ)} (g : SL(2, ℤ)) :
    realMatrix g ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ ↔ g ∈ Γ := by
  change Matrix.SpecialLinearGroup.mapGL ℝ g ∈ Γ.map _ ↔ _
  exact Subgroup.mem_map_iff_mem Matrix.SpecialLinearGroup.mapGL_injective

private theorem realMatrix_T : realMatrix T = ModularForm.TSL := by
  apply Subtype.ext
  simpa only [realMatrix, MonoidHom.coe_rangeRestrict, zpow_one,
    TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using (ModularForm.coe_TSL_zpow 1).symm

variable {N : ℕ} [NeZero N] (H : Subgroup (ZMod N)ˣ)

private abbrev kernelGroup := (gammaH H : Subgroup (GL (Fin 2) ℝ))

private def liftInfinity (x : (ZMod N)ˣ ⧸ H) : Gamma0 N :=
  Function.surjInv (Gamma0Map_toHomUnits_surjective (N := N)) x.out

omit [NeZero N] in
private theorem liftInfinity_label (x : (ZMod N)ˣ ⧸ H) :
    (Gamma0Map N).toHomUnits (liftInfinity H x) = x.out := Function.surjInv_eq _ _

private def infinityCoset (x : (ZMod N)ˣ ⧸ H) : 𝒮ℒ ⧸ (kernelGroup H).subgroupOf 𝒮ℒ :=
  QuotientGroup.mk (realMatrix ((liftInfinity H x) : SL(2, ℤ)))

omit [NeZero N] in
private theorem mem_gammaH (g : Gamma0 N) :
    (g : SL(2, ℤ)) ∈ gammaH H ↔ (Gamma0Map N).toHomUnits g ∈ H := by
  exact Subgroup.mem_map_iff_mem Subtype.val_injective

private theorem infinityCoset_injective : Function.Injective (infinityCoset H) := by
  intro x y h
  have hq := QuotientGroup.eq.mp h
  change (realMatrix ((liftInfinity H x) : SL(2, ℤ)))⁻¹ * realMatrix (liftInfinity H y) ∈ _ at hq
  rw [← map_inv, ← map_mul, real_mem] at hq
  have hg := (mem_gammaH H ((liftInfinity H x)⁻¹ * liftInfinity H y)).mp hq
  rw [map_mul, map_inv, liftInfinity_label, liftInfinity_label] at hg
  exact (Quotient.out_eq' x).symm.trans ((QuotientGroup.eq.mpr hg).trans (Quotient.out_eq' y))

private theorem infinityCoset_period (x : (ZMod N)ˣ ⧸ H) :
    Function.minimalPeriod (ModularForm.TSL • ·) (infinityCoset H x) = 1 := by
  apply Nat.dvd_one.mp
  apply (ModularForm.minimalPeriod_TSL_dvd_iff (realMatrix ((liftInfinity H x) : SL(2, ℤ))) 1).mpr
  have ht : T ∈ Gamma1 N := (Gamma1_mem N T).mpr (by simp [T])
  let t : Gamma0 N := ⟨T, Gamma1_in_Gamma0 N ht⟩
  have ht' : (Gamma0Map N).toHomUnits t = 1 := (mem_Gamma1_iff_toHomUnits_eq_one _).mp ht
  have h := (mem_gammaH H ((liftInfinity H x)⁻¹ * t * liftInfinity H x)).mpr (by
    simp only [map_mul, map_inv, ht', mul_one, inv_mul_cancel, H.one_mem])
  rw [pow_one, ← realMatrix_T, ← map_inv, ← map_mul, ← map_mul]
  exact (real_mem _).mpr h

private def infinityLifts : ((ZMod N)ˣ ⧸ H) ↪ ModularForm.CuspTranslationOrbit (kernelGroup H) where
  toFun x := ⟦infinityCoset H x⟧
  inj' := by
    intro x y h
    obtain ⟨⟨a, ⟨j, rfl⟩⟩, he⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
    have hfix := MulAction.minimalPeriod_eq_one_iff_fixedBy.mp (infinityCoset_period H y)
    have hj := MulAction.mem_fixedBy_zpow hfix j
    exact infinityCoset_injective H (he.symm.trans hj)

private theorem qOrder_smul {f : ℍ → ℂ} (ha : AnalyticAt ℂ (cuspFunction 1 f) 0)
    {a : ℂ} (h : a ≠ 0) :
    qExpansionOrderAtCusp 1 (a • f) = qExpansionOrderAtCusp 1 f := by
  simp only [qExpansionOrderAtCusp_def, UpperHalfPlane.qExpansion_smul ha]
  have hback := PowerSeries.le_order_smul (φ := a • qExpansion 1 f) (a := a⁻¹)
  rw [inv_smul_smul₀ h] at hback
  rw [le_antisymm hback (PowerSeries.le_order_smul (φ := qExpansion 1 f))]

/-- At every lift of infinity to the kernel, the slash is a nonzero scalar
multiple of the original eigenspace form and has precisely its Fourier order. -/
private theorem order_infinityLifts {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : cuspFormsWithCharacter k χ) (g : CuspForm (gammaH χ.toUnitHom.ker) k)
    (hg : (⇑g : ℍ → ℂ) = ⇑f.val) (x : (ZMod N)ˣ ⧸ χ.toUnitHom.ker) :
    ModularForm.orderAtCuspTranslationOrbit g (infinityLifts χ.toUnitHom.ker x) =
      qExpansionOrderAtCusp 1 f.val := by
  let δ := liftInfinity χ.toUnitHom.ker x
  change ModularForm.orderAtCuspTranslationOrbit _ ⟦infinityCoset χ.toUnitHom.ker x⟧ = _
  rw [ModularForm.orderAtCuspTranslationOrbit_mk, infinityCoset_period, Nat.cast_one,
    infinityCoset, SlashInvariantForm.quotientFunc_mk, hg]
  have hf := (mem_cuspFormsWithCharacter_iff.mp f.property) δ⁻¹
  change qExpansionOrderAtCusp 1 (⇑f.val ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)))⁻¹) = _
  rw [← map_inv]
  change qExpansionOrderAtCusp 1 (⇑f.val ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ) ((δ⁻¹ : Gamma0 N) : SL(2, ℤ))) = _
  rw [hf]
  exact qOrder_smul (ModularFormClass.analyticAt_cuspFunction_zero f.val one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N))
    ((((Gamma0Map N).toHomUnits δ⁻¹).isUnit.map χ).ne_zero)

/-- The first `d` positive coefficients distinguish forms when their joint
vanishing exceeds the valence budget after accounting for the singular cusps.
This version uses the `Γ₀` index for arbitrary characters whose cusps are all
singular. -/
theorem character_finrank_le_of_singular_cusps {k : ℤ} {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (d : ℕ) (hsing : cuspTerm K.contains = gamma0CuspCount N)
    (hb : (k : ℚ) * CongruenceIndex.psi N < 12 * ((gamma0CuspCount N : ℚ) + d)) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) ≤ d := by
  classical
  let H := χ.toUnitHom.ker
  let G := kernelGroup H
  let hp := TauCeti.one_mem_strictPeriods_Gamma1_map N
  let L := (cuspFormCoefficients (k := k) one_pos hp (fun i : Fin d ↦ i.val + 1)).comp
    (cuspFormsWithCharacter k χ).subtype
  suffices h : Function.Injective L by simpa using LinearMap.finrank_le_finrank_of_injective h
  apply (injective_iff_map_eq_zero _).mpr
  intro f hL
  apply Subtype.ext
  apply DFunLike.coe_injective
  change (⇑f.val : ℍ → ℂ) = 0
  by_contra hf
  have hfixed := charSpace_le_fixedDiamond k H χ.toUnitHom le_rfl f.property
  rw [fixedDiamond_eq_range] at hfixed
  obtain ⟨g, hg⟩ := hfixed
  have hcoe : (⇑g : ℍ → ℂ) = ⇑f.val := by
    simpa only [CuspForm.restrictₗ_apply, CuspForm.coe_restrict] using congrArg DFunLike.coe hg
  have hg0 : (⇑g : ℍ → ℂ) ≠ 0 := by simpa only [hcoe] using hf
  have hq : qExpansion 1 f.val ≠ 0 := by
    intro h
    exact hf ((qExpansion_eq_zero_iff one_pos (SlashInvariantFormClass.periodic_comp_ofComplex f.val hp)
      f.val.holo' (OnePoint.isBoundedAt_infty_iff.mp
        (ModularFormClass.bdd_at_cusps f.val Subgroup.isCusp_infty_of_finiteRelIndex))).mp h)
  have ho := PowerSeries.nat_le_order (qExpansion 1 f.val) (d + 1) (by
    intro i hi
    cases i with
    | zero => exact CuspFormClass.qExpansion_coeff_zero f.val one_pos hp
    | succ i => exact congrFun hL (⟨i, by omega⟩ : Fin d))
  have hor : (d : ℚ) + 1 ≤ qExpansionOrderAtCusp 1 f.val := by
    rw [qExpansionOrderAtCusp_def]
    have hn := ENat.toNat_le_toNat ho (PowerSeries.order_eq_top.not.mpr hq)
    simp only [ENat.toNat_natCast] at hn
    exact_mod_cast hn
  let E := infinityLifts H
  let S := Finset.univ.map E
  have hs := Finset.sum_le_sum (s := Finset.univ) (f := fun c ↦ (1 : ℚ) + if c ∈ S then (d : ℚ) else 0)
    (g := fun c ↦ (ModularForm.orderAtCuspTranslationOrbit g c : ℚ)) (by
      intro c _
      by_cases hc : c ∈ S
      · obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hc
        rw [ite_eq_left hc, ← hx, show E x = infinityLifts H x from rfl, order_infinityLifts f g hcoe]
        simpa only [add_comm] using hor
      · simpa only [ite_eq_right hc, add_zero] using
          (show (1 : ℚ) ≤ ModularForm.orderAtCuspTranslationOrbit g c by
            exact_mod_cast order_pos_at_cusp g hg0 c))
  have hS : S.card = H.index := by
    rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card, H.index_eq_card]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.sum_ite_mem, Finset.univ_inter, hS, ← Nat.card_eq_fintype_card] at hs
  have hcnt := kernel_cusp_count_of_singular K hsing
  rw [translation_orbit_card, hcnt, Nat.cast_mul] at hs
  have hi := finsum_nonneg (ModularForm.weightedOrderOfVanishingOnSubgroupOrbit_nonneg g)
  have hval := ModularForm.valence_formula_finiteIndex g hg0
  have hindex : Nat.card (𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ) = (gammaH H).index := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
      MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
      Subgroup.relIndex_top_right]
  rw [hindex, index_gammaH, Nat.cast_mul, CongruenceIndex.Gamma0_index'] at hval
  have hpos : (0 : ℚ) < H.index := by
    rw [Subgroup.index_eq_card]
    exact_mod_cast Nat.card_pos (α := (ZMod N)ˣ ⧸ H)
  have hh := mul_lt_mul_of_pos_right hb hpos
  change (gamma0CuspCount N : ℚ) * H.index + H.index * d ≤ _ at hs
  nlinarith only [hh, hs, hi, hval]

end WeightTwoCusps.Eisenstein
