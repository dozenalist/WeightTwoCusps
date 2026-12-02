module

public import Dimension.Character.FrickeOrder
public import Dimension.FLT.P2M.Sol.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin
import Mathlib.Tactic

/-! # Transporting Fricke places by deck transformations -/

@[expose] public noncomputable section

open UpperHalfPlane AlgebraicCurve ModularCurve.LevelN
open scoped MatrixGroups IntermediateField Pointwise
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (K : Type*) [Field K] [Algebra ℂ K]
  [Algebra (ModularCurve.LevelN.ring N) K] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) K]
  [IsFractionRing (ModularCurve.LevelN.ring N) K]

private theorem ordFun_deck (γ : SL(2, ℤ)) (τ : ℍ) (a : ModularCurve.LevelN.ring N) :
    ordFun N τ (ρHom N γ a) = ordFun N (γ⁻¹ • τ) a := by
  by_cases ha : a = 0
  · subst a; rw [map_zero, ordFun_zero' N τ rfl, ordFun_zero' N _ rfl]
  have hb : ρHom N γ a ≠ 0 := (map_ne_zero_iff _ (ρHom N γ).injective).mpr ha
  rw [ordFun_of_ne_zero N τ (fun h ↦ hb (Subtype.ext h)),
    ordFun_of_ne_zero N _ (fun h ↦ ha (Subtype.ext h))]
  congr 2
  exact_mod_cast ordAt_comp_smul γ⁻¹ a.val τ

theorem fricke_valuation_deck (γ : SL(2, ℤ)) (τ : ℍ) (x : K) :
    ordValuationK N K τ (σHom N K γ x) = ordValuationK N K (γ⁻¹ • τ) x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ModularCurve.LevelN.ring N) x
  rw [map_div₀, map_div₀, map_div₀, σHom_algebraMap, σHom_algebraMap]
  simp only [ordValuationK_algebraMap, ordFun_deck]

/-- The deck action on the algebraic place of an interior point agrees
with the usual linear fractional action on its lift. -/
theorem fricke_analyticPlace_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    SemilinearAut.ofAlgAut (σHom N K γ) • analyticPlace N K τ = analyticPlace N K (γ • τ) := by
  apply Place.ext
  rw [SemilinearAut.smul_toValuationSubring]
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    SemilinearAut.ofAlgAut_smul, mem_analyticPlace_iff, mem_analyticPlace_iff]
  rw [← map_inv, fricke_valuation_deck, inv_inv]

/-- Every automorphism over the j-line comes from an integral modular substitution. -/
theorem fricke_deck_surjective (E : IntermediateField ℂ K)
    (hE : IntermediateField.fixedField (σHom N K).range = E) (σ : K ≃ₐ[E] K) :
    ∃ γ : SL(2, ℤ), σHom N K γ = σ.restrictScalars ℂ := by
  subst E
  let H := (σHom N K).range
  let : Finite H := finite_range N K
  obtain ⟨s, hs⟩ := FixedPoints.toAlgAut_surjective H K σ
  obtain ⟨γ, hγ⟩ := s.property
  refine ⟨γ, hγ.trans ?_⟩
  ext x
  exact DFunLike.congr_fun hs x

end WeightTwoCusps.CharacterDimension
