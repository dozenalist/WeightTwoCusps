module

public import Dimension.Character.FrickePlacesCharacter
public import TauCeti.NumberTheory.ModularForms.Order.OfVanishing
import Mathlib.Tactic

/-! # Interior orders of discriminant-cleared character powers -/

@[expose] public noncomputable section

open AlgebraicCurve UpperHalfPlane ModularCurve.LevelN TauCeti
open scoped MatrixGroups Manifold ModularForm
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

local notation "n" => Fintype.card (ZMod N)ˣ

/-- Simultaneous interior normalization for j−j(τ) and every character form. -/
theorem exists_fricke_character_interior_scale (τ : ℍ) :
    let W := analyticPlace N E τ
    ∃ e : ℕ, 0 < e ∧
      (e : ℤ)*W.ord (jK N E - algebraMap ℂ E (jAnalytic τ)) =
        orderOfVanishingAt (fun z ↦ jAnalytic z - jAnalytic τ) τ ∧
      ∀ {k : ℕ} {χ : DirichletCharacter ℂ N} (f : modFormCharSpace (k : ℤ) χ.toUnitHom), f ≠ 0 →
        (e : ℤ)*W.ord (frickeCharacterPower E f).val = (12*n : ℕ)*orderOfVanishingAt f.val τ := by
  dsimp only
  obtain ⟨e, he, ho⟩ := exists_interior_frickeFraction_order N E τ
  have hring (a : ModularCurve.LevelN.ring N) (ha : a ≠ 0) :
      (e : ℤ)*(analyticPlace N E τ).ord (algebraMap _ E a) = orderOfVanishingAt a.val τ := by
    have hh := ho a 1 ha one_ne_zero
    change meromorphicOrderAt ((a.val / 1) ∘ ofComplex) (τ : ℂ) = _ at hh
    rw [div_one, map_one, div_one] at hh
    rw [orderOfVanishingAt_def, hh, WithTop.untop₀_coe]
  refine ⟨e, he, ?_, ?_⟩
  · have hj := hring (jSub N τ) (jSub_ne_zero N τ)
    rw [coe_jSub, jSub, map_sub, ← IsScalarTower.algebraMap_apply] at hj
    exact hj
  · intro k χ f hf
    obtain ⟨a,b,hb,hab,hx⟩ := represents_frickeCharacterPower E f
    have ha : a ≠ 0 := fun hz ↦ frickeCharacterPower_ne_zero E f hf (Subtype.ext (by simp [hx, hz]))
    have hf₀ : (⇑f.val : ℍ → ℂ) ≠ 0 := fun h ↦ hf (Subtype.ext (DFunLike.coe_injective h))
    have hpow₀ : (⇑f.val : ℍ → ℂ)^(12*n) ≠ 0 := by
      obtain ⟨z,hz⟩ := Function.ne_iff.mp hf₀
      exact fun h ↦ pow_ne_zero _ hz (congrFun h z)
    have hD₀ (i : ℕ) : ModularForm.discriminant^i ≠ 0 :=
      fun hz ↦ pow_ne_zero i (ModularForm.discriminant_ne_zero I) (congrFun hz I)
    have heq : a.val * ModularForm.discriminant^(k*n) = ⇑f.val^(12*n) * b.val := by
      funext z
      change a.val z * ModularForm.discriminant z ^ (k*n) = f.val z ^ (12*n) * b.val z
      rw [← hab]
      change (f.val z ^ (12*n) / ModularForm.discriminant z ^ (k*n) * b.val z) * _ = _
      field_simp [ModularForm.discriminant_ne_zero z]
    have ht := congrArg (fun F : ℍ → ℂ ↦ orderOfVanishingAt F τ) heq
    have hD : orderOfVanishingAt ModularForm.discriminant τ = 0 :=
      (orderOfVanishingAt_eq_zero_iff CuspForm.discriminant.holo'
        (fun h ↦ ModularForm.discriminant_ne_zero I (congrFun h I))).mpr (ModularForm.discriminant_ne_zero τ)
    rw [orderOfVanishingAt_mul (g := ModularForm.discriminant^(k*n)) (mdifferentiable_of_mem N a.property)
      (CuspForm.discriminant.holo'.pow _) (fun hz ↦ ha (Subtype.ext hz)) (hD₀ _),
      orderOfVanishingAt_mul (f := (⇑f.val : ℍ → ℂ)^(12*n)) (f.val.holo'.pow _)
      (mdifferentiable_of_mem N b.property) hpow₀ (fun hz ↦ hb (Subtype.ext hz)),
      orderOfVanishingAt_pow (f := ModularForm.discriminant) CuspForm.discriminant.holo', hD, mul_zero, add_zero,
      orderOfVanishingAt_pow (f := (⇑f.val : ℍ → ℂ)) f.val.holo', ← hring a ha, ← hring b hb] at ht
    rw [hx, div_eq_mul_inv, Place.ord_mul _ ((map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr ha)
      (inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr hb)), Place.ord_inv]
    linarith

/-- The actual order of the cleared power at τ, expressed without choosing
a uniformizer. This also applies at elliptic points. -/
theorem frickeCharacterPower_interior_order {k : ℕ} {χ : DirichletCharacter ℂ N}
    (f : modFormCharSpace (k : ℤ) χ.toUnitHom) (hf : f ≠ 0) (τ : ℍ) :
    let W := analyticPlace N E τ
    orderOfVanishingAt (fun z ↦ jAnalytic z - jAnalytic τ) τ * W.ord (frickeCharacterPower E f).val =
      W.ord (jK N E - algebraMap ℂ E (jAnalytic τ)) * (12*n : ℕ) * orderOfVanishingAt f.val τ := by
  dsimp only
  obtain ⟨e, _, hj, h⟩ := exists_fricke_character_interior_scale N E τ
  linear_combination (analyticPlace N E τ).ord (jK N E - algebraMap ℂ E (jAnalytic τ)) * (h f hf) -
    (analyticPlace N E τ).ord (frickeCharacterPower E f).val * hj

end WeightTwoCusps.CharacterDimension

