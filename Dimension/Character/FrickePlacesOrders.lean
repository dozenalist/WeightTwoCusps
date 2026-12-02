module

public import Dimension.Character.FrickePlacesCharacter
public import TauCeti.NumberTheory.ModularForms.Order.OfVanishing
import Mathlib.Tactic

/-! # Normalized Fricke orders of character powers

The same positive scale compares the analytic order and the algebraic order
for every fraction in one chart. At infinity the pole of j determines the
scale from the width N. -/

@[expose] public noncomputable section

open AlgebraicCurve CongruenceSubgroup UpperHalfPlane ModularCurve.LevelN
open scoped MatrixGroups Manifold ModularForm
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

theorem fricke_ordB_discriminant : ordB N ModularForm.discriminant = N := by
  have h := discriminant_order_at_width N
  rw [TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction
    ((good_discriminant N).analyticAt (castN_pos N)), ← ordB_cast (good_discriminant N)
    (castN_pos N) discriminant_ne_zero'] at h
  exact_mod_cast h

/-- Normalization at infinity, including the pole index of j and all fractions. -/
theorem exists_fricke_cusp_scale :
    ∃ e : ℕ, 0 < e ∧ (e : ℤ) * (cuspPlace N E).ord (jK N E) = -(N : ℤ) ∧
      ∀ a b : ModularCurve.LevelN.ring N, a ≠ 0 → b ≠ 0 →
        (e : ℤ) * (cuspPlace N E).ord (algebraMap _ E a / algebraMap _ E b) =
          ordInf N a.val - ordInf N b.val := by
  obtain ⟨e, he, ho⟩ := exists_cusp_frickeFraction_order N E
  have hj₀ : jGen N ≠ 0 := fun h ↦ (transcendental_jK N E).ne_zero (by simp [jK, h])
  have hj := ho (jGen N) 1 hj₀ one_ne_zero
  change ordInf N jAnalytic - ordInf N 1 = _ at hj
  rw [ordInf_jAnalytic, ordInf_one, sub_zero, map_one, div_one, fricke_ordB_discriminant] at hj
  exact ⟨e, he, hj.symm, fun a b ha hb ↦ (ho a b ha hb).symm⟩

theorem fricke_deck_order (γ : SL(2, ℤ)) (W : Place ℂ E) (y : E) :
    (SemilinearAut.ofAlgAut (σHom N E γ) • W).ord y = W.ord (σHom N E γ⁻¹ y) := by
  let S : SL(2, ℤ) →* SemilinearAut ℂ E := SemilinearAut.ofAlgAut.comp (σHom N E)
  change (S γ • W).ord y = W.ord (S γ⁻¹ • y)
  rw [map_inv]
  simpa only [smul_inv_smul] using SemilinearAut.ord_smul (S γ) W ((S γ)⁻¹ • y)

private theorem ordB_pow_good {F : ℍ → ℂ} (hF : Good N F) (hF₀ : F ≠ 0) (m : ℕ) :
    ordB N (F^m) = m * ordB N F := by
  have hn (i : ℕ) : F^i ≠ 0 := by
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hF₀
    exact fun hz ↦ (pow_ne_zero i hτ) (congrFun hz τ)
  induction m with
  | zero => rw [pow_zero, ordB_one, zero_mul]
  | succ m ih =>
    rw [pow_succ, ordB_mul (castN_pos N) (hF.pow m) hF (hn m) hF₀, ih, Nat.succ_mul]

local notation "n" => Fintype.card (ZMod N)ˣ

private theorem clearedCharacterPower_translate {k : ℕ} {χ : DirichletCharacter ℂ N}
    (f : modFormCharSpace (k : ℤ) χ.toUnitHom) (γ : SL(2, ℤ)) (τ : ℍ) :
    (⇑f.val ∣[(k : ℤ)] γ) τ ^ (12*n) / ModularForm.discriminant τ ^ (k*n) =
      clearedCharacterPower f (γ • τ) := by
  let D := (CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow (k*n)
  have hD : ⇑D = ModularForm.discriminant ^ (k*n) := ModularForm.coe_pow _ _
  have hw : ((12*n : ℕ) : ℤ)*k = ((k*n : ℕ) : ℤ)*12 := by push_cast; ring
  have h := ModularForm.div_slash_SL2 (((12*n : ℕ) : ℤ)*k) (((k*n : ℕ) : ℤ)*12)
    γ (⇑f.val ^ (12*n)) ⇑D
  rw [show ((12*n : ℕ) : ℤ)*k - ((k*n : ℕ) : ℤ)*12 = 0 by omega,
    slash_pow, show (⇑D ∣[((k*n : ℕ) : ℤ)*12] γ) = ⇑D from D.slash_action_eq' _ ⟨γ, rfl⟩] at h
  simpa only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, hD, clearedCharacterPower,
    Pi.div_apply, Pi.pow_apply] using (congrFun h τ).symm

/-- The exact order at the translate indexed by γ uses the first nonzero
Fourier exponent of f slashed by γ in the q-coordinate of width N. -/
theorem frickeCharacterPower_cusp_order {k : ℕ} {χ : DirichletCharacter ℂ N}
    (f : modFormCharSpace (k : ℤ) χ.toUnitHom) (hf : f ≠ 0) (γ : SL(2, ℤ)) :
    let W := SemilinearAut.ofAlgAut (σHom N E γ) • cuspPlace N E
    (N : ℤ) * (W.ord (frickeCharacterPower E f).val - ((k*n : ℕ) : ℤ)*W.ord (jK N E)) =
      -W.ord (jK N E) * (12*n : ℕ) * (ordB N (⇑f.val ∣[(k : ℤ)] γ) : ℤ) := by
  dsimp only
  obtain ⟨a,b,hb,hab,hx⟩ := represents_frickeCharacterPower E f
  have hfx := frickeCharacterPower_ne_zero E f hf
  have ha : a ≠ 0 := fun hz ↦ hfx (Subtype.ext (by simp [hx, hz]))
  let G : ℍ → ℂ := ⇑f.val ∣[(k : ℤ)] γ
  have hG : Good N G :=
    ⟨gamma1_slash_periodic f.val γ, f.val.holo'.slash _ _, ModularFormClass.bdd_at_infty_slash f.val γ⟩
  have hGn : G ≠ 0 := (SlashAction.slash_eq_zero_iff _ _ _).not.mpr
    (fun h ↦ hf (Subtype.ext (DFunLike.coe_injective h)))
  have hGn' : G ^ (12*n) ≠ 0 := by
    obtain ⟨τ,hτ⟩ := Function.ne_iff.mp hGn
    exact fun hz ↦ pow_ne_zero _ hτ (congrFun hz τ)
  have hr : (G^(12*n) / ModularForm.discriminant^(k*n)) * (ρHom N γ⁻¹ b).val = (ρHom N γ⁻¹ a).val := by
    funext τ
    change (G τ ^ (12*n) / ModularForm.discriminant τ ^ (k*n)) * _ = _
    rw [coe_ρHom_apply, coe_ρHom_apply, inv_inv, clearedCharacterPower_translate N f γ]
    exact congrFun hab (γ • τ)
  obtain ⟨e, he, hj, hfrac⟩ := exists_fricke_cusp_scale N E
  have hao := (map_ne_zero_iff _ (ρHom N γ⁻¹).injective).mpr ha
  have hbo := (map_ne_zero_iff _ (ρHom N γ⁻¹).injective).mpr hb
  have h := hfrac _ _ hao hbo
  rw [ordInf_cleared_fraction N (hG.pow _) hGn' _ hao hbo hr,
    ordB_pow_good N hG hGn, fricke_ordB_discriminant] at h
  push_cast at h
  simp only [fricke_deck_order, σHom_jK]
  rw [hx, map_div₀, σHom_algebraMap, σHom_algebraMap]
  change (N : ℤ) * (_ - ((k*n : ℕ) : ℤ) * _) = _ * (12*n : ℕ) * (ordB N G : ℤ)
  push_cast
  linear_combination -((cuspPlace N E).ord (jK N E)) * h +
    ((cuspPlace N E).ord (algebraMap _ E (ρHom N γ⁻¹ a) / algebraMap _ E (ρHom N γ⁻¹ b))) * hj

end WeightTwoCusps.CharacterDimension

