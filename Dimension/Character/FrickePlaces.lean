module

public import Dimension.Character.FrickePlacesAction
public import Dimension.FLT.P2M.Sol.S_WLight_levelOne_hauptmodul_package
public import Dimension.FLT.P2M.Sol.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF
public import Dimension.FLT.Definitions.Def_AlgebraicCurve_PlaceEvaluation
import Mathlib.Tactic

/-! # Coverage of the Fricke places by analytic points and cusps

Over a finite value of j the extension is Galois, so one analytic lift and all
its deck translates cover the entire fibre. At infinity use the same argument
with the coordinate 1/j. -/

@[expose] public noncomputable section

open UpperHalfPlane AlgebraicCurve ModularCurve.LevelN
open scoped MatrixGroups IntermediateField Pointwise
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound
open P2MW.S_AlgebraicCurve_Place_ord_restrictAlong_eq_natCard_algHom_of_isGalois.P2MKcA.HilbertB

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (K : Type*) [Field K] [Algebra ℂ K]
  [Algebra (ModularCurve.LevelN.ring N) K] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) K]
  [IsFractionRing (ModularCurve.LevelN.ring N) K]

/-- Deck transformations act transitively above a fixed finite coordinate. -/
theorem exists_fricke_deck_of_common_zero {t : K}
    (hE : IntermediateField.fixedField (σHom N K).range = ℂ⟮t⟯)
    (c : ℂ) (P W : Place ℂ K) (hP : 0 < P.ord (t - algebraMap ℂ K c))
    (hW : 0 < W.ord (t - algebraMap ℂ K c)) :
    ∃ γ : SL(2, ℤ), SemilinearAut.ofAlgAut (σHom N K γ) • P = W := by
  let : FiniteDimensional ℂ⟮t⟯ K := hE ▸ finiteDimensional_fixedField N K
  let : IsGalois ℂ⟮t⟯ K := hE ▸ isGalois_fixedField N K
  obtain ⟨s, hs⟩ := exists_smul_eq_of_ord_pos t c P hP W hW
  obtain ⟨γ, hγ⟩ := fricke_deck_surjective N K ℂ⟮t⟯ hE s
  exact ⟨γ, by rw [hγ]; exact hs⟩

private theorem exists_finite_coordinate {t : K} (ht : Transcendental ℂ t)
    [FiniteDimensional ℂ⟮t⟯ K] (W : Place ℂ K) (hw : 0 ≤ W.ord t) :
    ∃ c : ℂ, 0 < W.ord (t - algebraMap ℂ K c) := by
  have hne (c : ℂ) : t ≠ algebraMap ℂ K c := fun h ↦ ht (h ▸ isAlgebraic_algebraMap c)
  have ht0 : t ≠ 0 := by simpa using hne 0
  have hm := mem_of_ord_nonneg W ht0 hw
  have hd := Place.deg_eq_one_of_isAlgClosed W (Place.deg_ne_zero_of_finiteDimensional_adjoin t ht W)
  have hs : W.IsRational := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).surjective
  let c := W.evalAt t
  have hm' := sub_mem hm (W.algebraMap_mem' c)
  refine ⟨c, (W.mem_maximalIdeal_iff_ord_pos (sub_ne_zero.mpr (hne c)) hm').mp ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff]
  have hx : (⟨t - algebraMap ℂ K c, hm'⟩ : W.toValuationSubring) =
      ⟨t, hm⟩ - algebraMap ℂ W.toValuationSubring c := by
    apply Subtype.ext
    change t - algebraMap ℂ K c = t - (algebraMap ℂ W.toValuationSubring c : K)
    rw [Place.coe_algebraMap]
  rw [hx, map_sub, sub_eq_zero, ← W.algebraMap_evalAt hs hm,
    IsScalarTower.algebraMap_apply ℂ W.toValuationSubring W.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq]

/-- Every place at which j is regular comes from a point of the upper half-plane. -/
theorem exists_interior_frickePlace_of_ord_j_nonneg (W : Place ℂ K)
    (h : 0 ≤ W.ord (jK N K)) : ∃ τ : ℍ, analyticPlace N K τ = W := by
  let : FiniteDimensional ℂ⟮jK N K⟯ K := fixedField_eq N K ▸ finiteDimensional_fixedField N K
  obtain ⟨c, hc⟩ := exists_finite_coordinate K (transcendental_jK N K) W h
  have hsurj : Function.Surjective jAnalytic :=
    P2MW.S_WLight_levelOne_hauptmodul_package.WLight.j_surjective
  obtain ⟨τ, rfl⟩ := hsurj c
  obtain ⟨γ, hγ⟩ := exists_fricke_deck_of_common_zero N K (fixedField_eq N K)
    (jAnalytic τ) _ W (ord_jSub_pos N K τ) hc
  exact ⟨γ • τ, (fricke_analyticPlace_smul N K γ τ).symm.trans hγ⟩

/-- Every pole of j is a translate of the q-expansion place at infinity. -/
theorem exists_cusp_frickePlace_of_ord_j_neg (W : Place ℂ K) (h : W.ord (jK N K) < 0) :
    ∃ γ : SL(2, ℤ), SemilinearAut.ofAlgAut (σHom N K γ) • cuspPlace N K = W := by
  apply exists_fricke_deck_of_common_zero N K ((fixedField_eq N K).trans (adjoin_inv_eq (jK N K)).symm) 0
  · simpa only [map_zero, sub_zero, Place.ord_inv, neg_pos] using ord_jK_neg N K
  · simpa only [map_zero, sub_zero, Place.ord_inv, neg_pos] using h

/-- The analytic upper half-plane and the translates of the cusp at infinity
account for all places of the full-level Fricke function field. -/
theorem frickePlaces_covered (W : Place ℂ K) :
    (∃ τ : ℍ, analyticPlace N K τ = W) ∨
    ∃ γ : SL(2, ℤ), SemilinearAut.ofAlgAut (σHom N K γ) • cuspPlace N K = W := by
  rcases le_or_gt 0 (W.ord (jK N K)) with h | h
  · exact Or.inl (exists_interior_frickePlace_of_ord_j_nonneg N K W h)
  · exact Or.inr (exists_cusp_frickePlace_of_ord_j_neg N K W h)

end WeightTwoCusps.CharacterDimension
