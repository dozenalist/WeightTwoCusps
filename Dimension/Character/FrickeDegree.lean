module

public import Dimension.Character.FrickeModel
import Mathlib.Tactic

/-! # The degree of the j-map on the Γ₀ Fricke field -/

@[expose] public noncomputable section
open AlgebraicCurve CongruenceSubgroup ModularCurve.LevelN
open scoped IntermediateField
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound (entry_10_eq_zero_of_mem_Gpm)

namespace WeightTwoCusps.CharacterDimension
variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

theorem fricke_finrank_over_gamma0 : Module.finrank (gamma0FrickeField N E) E =
    (Gpm N).relIndex (Gamma0 N) := by
  let H := ((σHom N E).comp (Gamma0 N).subtype).range
  have h : H ≤ (σHom N E).range := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ.val, rfl⟩
  have := finite_range N E
  have : Finite H := Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  let := Fintype.ofFinite H
  have he : (Gamma0 N).map (σHom N E) = H := by
    rw [← (Gamma0 N).range_subtype, MonoidHom.map_range]
  rw [← ker_σHom_eq N E, Subgroup.relIndex_ker, he, Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card H E

/-- The degree of the j-map on X₀(N) equals the index of Γ₀(N) in SL₂(ℤ). -/
theorem fricke_j_finrank_eq_index : Module.finrank ℂ⟮gamma0FrickeJ N E⟯ (gamma0FrickeField N E) =
    (Gamma0 N).index := by
  let L := gamma0FrickeField N E
  let B := ℂ⟮gamma0FrickeJ N E⟯
  let J := B.map L.val
  have hJ : J = IntermediateField.fixedField (σHom N E).range := by
    rw [fixedField_eq]
    simp only [J, B, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let e : B ≃ₐ[ℂ] J := B.equivMap L.val
  letI : Algebra B E := ((algebraMap L E).comp (algebraMap B L)).toAlgebra
  have : IsScalarTower B L E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hdim : Module.finrank B E = Module.finrank J E :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl E) (RingHom.ext fun _ ↦ rfl)
  have hd := Module.finrank_mul_finrank B L E
  rw [hdim, hJ, finrank_fixedField] at hd
  have hle : Gpm N ≤ Gamma0 N := fun _ hg ↦ Gamma0_mem.mpr (entry_10_eq_zero_of_mem_Gpm N hg)
  have h := Subgroup.relIndex_mul_index hle
  change Module.finrank B L = _
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Module.finrank L E from by
    have := gamma0FrickeField_finiteDimensional N E
    exact Module.finrank_pos)
  rw [show Module.finrank L E = _ from fricke_finrank_over_gamma0 N E] at hd ⊢
  exact hd.trans (by simpa only [Nat.mul_comm] using h.symm)

end WeightTwoCusps.CharacterDimension
