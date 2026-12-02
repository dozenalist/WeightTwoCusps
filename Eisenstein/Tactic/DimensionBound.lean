module

public import Eisenstein.Tactic.Valence
public import Eisenstein.Tactic.Basis

/-! # Bounding the dimension by vanishing at all cusps

Each strict cusp translation orbit contributes at least one to the valence
of a nonzero cusp form. Vanishing of the first `d` positive coefficients
at infinity costs an additional `d`.
-/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open UpperHalfPlane CongruenceSubgroup TauCeti

namespace WeightTwoCusps.Eisenstein

theorem cusp_finrank_le_of_valence {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (hp : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods) (d : ℕ)
    (hb : (k : ℚ) * Γ.index <
      12 * (Nat.card (ModularForm.CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ))) + (d : ℚ))) :
    Module.finrank ℂ (CuspForm Γ k) ≤ d := by
  classical
  let G : Subgroup (GL (Fin 2) ℝ) := Γ
  let inftyOrbit : ModularForm.CuspTranslationOrbit G :=
    ⟦(QuotientGroup.mk 1 : 𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ)⟧
  let L := cuspFormCoefficients (k := k) one_pos hp (fun i : Fin d ↦ i.val + 1)
  suffices h : Function.Injective L by
    simpa using (LinearMap.finrank_le_finrank_of_injective h)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hL
  apply DFunLike.coe_injective
  by_contra hf
  have hq : qExpansion 1 f ≠ 0 := by
    intro h
    exact hf ((qExpansion_eq_zero_iff one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f hp)
      f.holo' (OnePoint.isBoundedAt_infty_iff.mp
        (ModularFormClass.bdd_at_cusps f Subgroup.isCusp_infty_of_finiteRelIndex))).mp h)
  have ho := PowerSeries.nat_le_order (qExpansion 1 f) (d + 1) (by
    intro i hi
    cases i with
    | zero => exact CuspFormClass.qExpansion_coeff_zero f one_pos hp
    | succ j => exact congrFun hL (⟨j, by omega⟩ : Fin d))
  have hw : TauCeti.Subgroup.integerCuspWidth G = 1 := Nat.dvd_one.mp
    (TauCeti.Subgroup.natCast_mem_strictPeriods_iff.mp
      (by simpa only [Nat.cast_one] using hp : ((1 : ℕ) : ℝ) ∈ G.strictPeriods))
  have hinf : (d : ℚ) + 1 ≤ ModularForm.orderAtCuspTranslationOrbit f inftyOrbit := by
    have hnat := ENat.toNat_le_toNat ho (PowerSeries.order_eq_top.not.mpr hq)
    simp only [ENat.toNat_natCast] at hnat
    rw [show ModularForm.orderAtCuspTranslationOrbit f inftyOrbit =
      qExpansionOrderAtCusp 1 f by simp [inftyOrbit, hw], qExpansionOrderAtCusp_def]
    exact_mod_cast hnat
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (f := fun c ↦ (1 : ℚ) + if c = inftyOrbit then (d : ℚ) else 0)
    (g := fun c ↦ (ModularForm.orderAtCuspTranslationOrbit f c : ℚ)) (by
      intro c _
      by_cases he : c = inftyOrbit
      · simpa [he, add_comm] using hinf
      · simpa [he] using (show (1 : ℚ) ≤ ModularForm.orderAtCuspTranslationOrbit f c by
          exact_mod_cast (order_pos_at_cusp f hf c)))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Nat.card_eq_fintype_card] at hsum
  have hi := finsum_nonneg (ModularForm.weightedOrderOfVanishingOnSubgroupOrbit_nonneg f)
  have hval := ModularForm.valence_formula_finiteIndex f hf
  have hindex : Nat.card (𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ) = Γ.index := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
      MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
      Subgroup.relIndex_top_right]
  rw [hindex] at hval
  linarith

theorem character_finrank_le_of_valence {N : ℕ} [NeZero N] {k : ℤ}
    (χ : DirichletCharacter ℂ N) (d : ℕ)
    (hb : (k : ℚ) * ((N : ℚ) ^ 2 * ∏ p ∈ N.primeFactors, (1 - 1 / (p : ℚ) ^ 2)) <
      12 * ((gamma1CuspSum N : ℚ) + d)) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) ≤ d := by
  apply (Submodule.finrank_le _).trans
  apply cusp_finrank_le_of_valence (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  rwa [gamma1_translation_orbit_card, CongruenceIndex.index_Gamma1_eq_prime_product]

theorem principal_finrank_le_of_valence {N : ℕ} [NeZero N] {k : ℤ} (d : ℕ)
    (hb : (k : ℚ) * CongruenceIndex.psi N < 12 * ((gamma0CuspCount N : ℚ) + d)) :
    Module.finrank ℂ (cuspFormsWithCharacter k (1 : DirichletCharacter ℂ N)) ≤ d := by
  rw [(cuspFormsTrivialEquiv N k).finrank_eq]
  apply cusp_finrank_le_of_valence (TauCeti.one_mem_strictPeriods_Gamma0_map N)
  rw [translation_orbit_card, CongruenceIndex.Gamma0_index']
  change (k : ℚ) * CongruenceIndex.psi N < 12 * ((gamma0GeometricCuspCount N : ℚ) + d)
  rwa [gamma0GeometricCuspCount_eq_cuspCount]

end WeightTwoCusps.Eisenstein

/-- Discharge a numerical upper bound using the strict cusp widths at the level. -/
macro "eisenstein_dimension_bound" : tactic =>
  `(tactic| first
    | exact WeightTwoCusps.Eisenstein.principal_finrank_le_of_valence _ (by decide +kernel)
    | exact WeightTwoCusps.Eisenstein.character_finrank_le_of_valence _ _ (by decide +kernel))
