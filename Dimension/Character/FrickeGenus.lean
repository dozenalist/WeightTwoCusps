module

public import Dimension.Gamma.Relation

/-! # The genus of the full-level Fricke field

The algebraic genus bound and the analytic principal-level dimension relation
coincide. Thus the map evaluating regular differentials on the upper half-plane
gives every weight-two cusp form of principal level.
-/

@[expose] public noncomputable section

open AlgebraicCurve ModularCurve.LevelN
open P2MW.S_ModularCurve_twelve_mul_add_mul_index_le_finrank_cuspForm_Gamma.ModularCurve
open P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_cuspForm_injective.ModularCurve.LevelN

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N]
variable (K : Type*) [Field K] [Algebra ℂ K] [Algebra (ring N) K]
  [IsScalarTower ℂ (ring N) K] [IsFractionRing (ring N) K]

/-- The algebraic genus of the Fricke field is exactly the analytic dimension
of the weight-two principal-level cusp forms, for every level at least two. -/
theorem fricke_genus_eq_finrank (hN : 2 ≤ N) :
    genusFF ℂ K = Module.finrank ℂ (gammaCuspForms N) := by
  obtain ⟨_, _, _, _, _, htr, hfd, _, _⟩ := exists_monoidHom_algEquiv_fixedField_eq_adjoin N K
  obtain ⟨_, _, _, hfin, hg⟩ := GenusBoundAssembly.curve_package htr hfd
  haveI := hfin
  refine le_antisymm (hg.trans_le ?_) ?_
  · exact LinearMap.finrank_le_finrank_of_injective (CuspFormAssembly.Φ_injective N K)
  · have h := twelve_mul_add_mul_index_le_genusFF N hN K
    rw [← gammaCuspForms_dimension_relation N hN] at h
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right h) (by omega)

/-- Regular differentials on the Fricke field have the weight-two cusp-form dimension. -/
theorem fricke_regularDifferentials_finrank (hN : 2 ≤ N) :
    Module.finrank ℂ (regularDifferentials ℂ K) = Module.finrank ℂ (gammaCuspForms N) := by
  obtain ⟨_, _, _, _, _, htr, hfd, _, _⟩ := exists_monoidHom_algEquiv_fixedField_eq_adjoin N K
  obtain ⟨_, _, _, _, hg⟩ := GenusBoundAssembly.curve_package htr hfd
  exact hg.symm.trans (fricke_genus_eq_finrank N K hN)

/-- The analytic evaluation map on regular differentials is an isomorphism. -/
def frickeRegularDifferentialsEquiv (hN : 2 ≤ N) :
    regularDifferentials ℂ K ≃ₗ[ℂ] gammaCuspForms N :=
  LinearEquiv.ofInjectiveOfFinrankEq (CuspFormAssembly.Φ N K) (CuspFormAssembly.Φ_injective N K)
    (fricke_regularDifferentials_finrank N K hN)

@[simp]
theorem frickeRegularDifferentialsEquiv_toLinearMap (hN : 2 ≤ N) :
    (frickeRegularDifferentialsEquiv N K hN).toLinearMap = CuspFormAssembly.Φ N K := rfl

end WeightTwoCusps.CharacterDimension
