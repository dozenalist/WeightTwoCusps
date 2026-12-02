module

public import Dimension.FLT.P2M.Sol.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF
public import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula
import Mathlib.Tactic

/-! # Exact local degree of the classical j-coordinate

Apply the weight-twelve valence bound to E₄³−j(τ)Δ. At i and ρ this form
is respectively E₆² and E₄³, which supplies the matching lower bound. -/

@[expose] public noncomputable section

open UpperHalfPlane ModularCurve.LevelN TauCeti
open scoped MatrixGroups ModularForm Manifold
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
  (jAnalytic_smul)
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces

namespace WeightTwoCusps.CharacterDimension

theorem fricke_j_interior_order (τ : ℍ) :
    orderOfVanishingAt (fun z ↦ jAnalytic z - jAnalytic τ) τ =
      (TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' τ) : ℤ) := by
  let q : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ := Quotient.mk'' τ
  let G : ℍ → ℂ := fun z ↦ jAnalytic z - jAnalytic τ
  have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := by
    simpa only [coe_jSub] using mdifferentiable_of_mem 1 (jSub 1 τ).property
  have hG₀ : G ≠ 0 := fun hz ↦ jSub_ne_zero 1 τ (Subtype.ext ((coe_jSub 1 τ).trans hz))
  have hΔ₀ : ModularForm.discriminant ≠ 0 := fun h ↦ ModularForm.discriminant_ne_zero I (congrFun h I)
  let F : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
    jAnalytic τ • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  have hFapp (z : ℍ) : F z = ModularForm.E₄ z ^ 3 - jAnalytic τ * ModularForm.discriminant z := by
    have hz := congrFun (ModularForm.coe_pow ModularForm.E₄ 3) z
    simpa only [F, sub_apply, ModularForm.coe_mcast, smul_apply, smul_eq_mul,
      ModularFormClass.coe_modularForm, CuspForm.coe_discriminant, Pi.pow_apply] using
      congrArg (fun a : ℂ ↦ a - jAnalytic τ * ModularForm.discriminant z) hz
  have hF : G * ModularForm.discriminant = ⇑F := by
    funext z
    rw [hFapp]
    change (ModularForm.E₄ z ^ 3 / ModularForm.discriminant z - jAnalytic τ) * _ = _
    rw [sub_mul, div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero z)]
  have hF₀ : (⇑F : ℍ → ℂ) ≠ 0 := by
    rw [← hF]
    exact fun hz ↦ (UpperHalfPlane.mul_eq_zero_iff hG CuspForm.discriminant.holo').mp hz |>.elim hG₀ hΔ₀
  have horders : orderOfVanishingAt G τ = TauCeti.ModularForm.orderOfVanishingOnOrbit F q := by
    rw [show q = Quotient.mk'' τ from rfl, TauCeti.ModularForm.orderOfVanishingOnOrbit_mk]
    rw [← hF, orderOfVanishingAt_mul (g := ModularForm.discriminant) hG CuspForm.discriminant.holo' hG₀ hΔ₀,
      (orderOfVanishingAt_eq_zero_iff (f := ModularForm.discriminant) CuspForm.discriminant.holo' hΔ₀).mpr
        (ModularForm.discriminant_ne_zero τ), add_zero]
  change orderOfVanishingAt G τ = (TauCeti.ModularGroup.ellipticOrder q : ℤ)
  apply le_antisymm
  · have hu := TauCeti.ModularForm.twelve_mul_orderOfVanishingOnOrbit_le_weight_mul_ellipticOrder F hF₀ q
    rw [horders]
    omega
  · by_cases hi : q = Quotient.mk'' I
    · obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ), γ • I = τ := Quotient.exact' hi
      have hj : jAnalytic τ = 1728 := by rw [← hγ, jAnalytic_smul, jAnalytic_I]
      have hF₆ : ⇑F = (⇑ModularForm.E₆ : ℍ → ℂ)^2 := by
        funext z
        rw [hFapp, hj, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
        change _ = ModularForm.E₆ z ^ 2
        ring
      have h₆ : (⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
        EisensteinSeries.E_ne_zero (k := 6) (by decide) (by decide) (DFunLike.coe_injective h)
      have hp := (orderOfVanishingAt_pos_iff (f := (⇑ModularForm.E₆ : ℍ → ℂ)) ModularForm.E₆.holo' h₆).mpr E₆_I
      rw [horders, hi, TauCeti.ModularGroup.ellipticOrder_I, TauCeti.ModularForm.orderOfVanishingOnOrbit_mk,
        hF₆, orderOfVanishingAt_pow (f := (⇑ModularForm.E₆ : ℍ → ℂ)) ModularForm.E₆.holo']
      norm_num
      omega
    by_cases hρ : q = Quotient.mk'' ρ
    · obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ), γ • ρ = τ := Quotient.exact' hρ
      have hr : rho = ρ := by
        apply UpperHalfPlane.ext
        rw [coe_rho]
        apply Complex.ext <;> norm_num [UpperHalfPlane.ρ]
      have hj : jAnalytic τ = 0 := by rw [← hγ, jAnalytic_smul, ← hr, jAnalytic_rho]
      have hF₄ : ⇑F = (⇑ModularForm.E₄ : ℍ → ℂ)^3 := by
        funext z
        rw [hFapp, hj, zero_mul, sub_zero]
        rfl
      have h₄ : (⇑ModularForm.E₄ : ℍ → ℂ) ≠ 0 := fun h ↦
        EisensteinSeries.E_ne_zero (k := 4) (by decide) (by decide) (DFunLike.coe_injective h)
      have hp := (orderOfVanishingAt_pos_iff (f := (⇑ModularForm.E₄ : ℍ → ℂ)) ModularForm.E₄.holo' h₄).mpr
        (show ModularForm.E₄ ρ = 0 from hr ▸ E₄_rho)
      rw [horders, hρ, TauCeti.ModularGroup.ellipticOrder_ρ, TauCeti.ModularForm.orderOfVanishingOnOrbit_mk,
        hF₄, orderOfVanishingAt_pow (f := (⇑ModularForm.E₄ : ℍ → ℂ)) ModularForm.E₄.holo']
      norm_num
      omega
    · rw [TauCeti.ModularGroup.ellipticOrder_eq_one_of_orbit_ne_I_of_orbit_ne_ρ hi hρ]
      have h := (orderOfVanishingAt_pos_iff hG hG₀).mpr (show G τ = 0 from sub_self _)
      omega

end WeightTwoCusps.CharacterDimension

