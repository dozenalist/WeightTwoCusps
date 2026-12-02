module

public import Dimension.Character.FrickePlacesBounds
public import Dimension.Character.CharacterDivisor
public import Dimension.Character.CuspJets
import Mathlib.Tactic

/-! # Pole orders of a cleared character power on the full-level cover -/

@[expose] public noncomputable section

open AlgebraicCurve CongruenceSubgroup UpperHalfPlane ModularCurve.LevelN
open scoped MatrixGroups Manifold ModularForm
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

omit [NeZero N] in
private theorem slash_cleared_cusp (t : ℕ) (F : CuspForm (Gamma1 N) ((t : ℤ)*12))
    (γ : SL(2, ℤ)) (τ : ℍ) :
    (⇑F ∣[(t : ℤ)*12] γ) τ / ModularForm.discriminant τ ^ t =
      F (γ • τ) / ModularForm.discriminant (γ • τ) ^ t := by
  let D := (CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow t
  have hD : ⇑D = ModularForm.discriminant ^ t := ModularForm.coe_pow _ _
  have h := ModularForm.div_slash_SL2 ((t : ℤ)*12) ((t : ℤ)*12) γ ⇑F ⇑D
  rw [sub_self, show (⇑D ∣[(t : ℤ)*12] γ) = ⇑D from D.slash_action_eq' _ ⟨γ, rfl⟩] at h
  simpa only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, hD,
    Pi.div_apply, Pi.pow_apply] using (congrFun h τ).symm

/-- The pole bound for a power of Δ dividing a genuine cusp form holds at
every place of the principal-level function field. -/
theorem fricke_cuspForm_orders (t : ℕ) (F : CuspForm (Gamma1 N) ((t : ℤ)*12))
    {x : E} (hx : x ≠ 0) (hr : RepresentsFricke N E (⇑F / ModularForm.discriminant ^ t) x)
    (W : Place ℂ E) :
    (0 ≤ W.ord (jK N E) → 0 ≤ W.ord x) ∧
      (W.ord (jK N E) < 0 → (t : ℤ) * W.ord (jK N E) < W.ord x) := by
  obtain ⟨a,b,hb,hab,rfl⟩ := hr
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hx
  have hF₀ : (⇑F : ℍ → ℂ) ≠ 0 := by
    intro hz
    apply ha
    apply Subtype.ext
    funext τ
    have ht := congrFun hab τ
    change a.val τ = 0
    simpa only [hz, Pi.mul_apply, Pi.div_apply, Pi.zero_apply, zero_div, zero_mul] using ht.symm
  constructor
  · intro hW
    apply frickeFraction_cleared_interior_nonneg N E W hW _ ha hb hab
    exact F.holo'.div (CuspForm.discriminant.holo'.pow t)
      (fun τ ↦ pow_ne_zero _ (ModularForm.discriminant_ne_zero τ))
  · intro hW
    obtain ⟨γ, rfl⟩ := exists_cusp_frickePlace_of_ord_j_neg N E W hW
    let S : SL(2, ℤ) →* SemilinearAut ℂ E := SemilinearAut.ofAlgAut.comp (σHom N E)
    have ho (y : E) : (S γ • cuspPlace N E).ord y = (cuspPlace N E).ord (σHom N E γ⁻¹ y) := by
      change _ = (cuspPlace N E).ord (S γ⁻¹ • y)
      rw [map_inv]
      simpa only [smul_inv_smul] using SemilinearAut.ord_smul (S γ) (cuspPlace N E) ((S γ)⁻¹ • y)
    change (t : ℤ) * (S γ • cuspPlace N E).ord (jK N E) < (S γ • cuspPlace N E).ord _
    rw [ho, ho, σHom_jK, map_div₀, σHom_algebraMap, σHom_algebraMap]
    let g : ℍ → ℂ := ⇑F ∣[(t : ℤ)*12] γ
    have hg : Good N g :=
      ⟨slash_periodic F γ, F.holo'.slash _ _, ModularFormClass.bdd_at_infty_slash F γ⟩
    have hg₀ : g ≠ 0 := (SlashAction.slash_eq_zero_iff _ _ _).not.mpr hF₀
    have hz : cuspFunction N g 0 = 0 := by
      rw [cuspFunction_apply_zero (castN_pos N) (hg.analyticAt (castN_pos N)) hg.periodic]
      exact (CuspFormClass.zero_at_infty_slash F γ).valueAtInfty_eq_zero
    apply frickeFraction_cleared_cusp_gt N E hg hg₀ hz t
      ((map_ne_zero_iff _ (ρHom N γ⁻¹).injective).mpr ha)
      ((map_ne_zero_iff _ (ρHom N γ⁻¹).injective).mpr hb)
    funext τ
    change (g τ / ModularForm.discriminant τ ^ t) * (ρHom N γ⁻¹ b).val τ = (ρHom N γ⁻¹ a).val τ
    rw [coe_ρHom_apply, coe_ρHom_apply, inv_inv, slash_cleared_cusp t F γ]
    exact congrFun hab (γ • τ)

local notation "n" => Fintype.card (ZMod N)ˣ

/-- The function associated to a nonzero character cusp form is regular away
from the poles of j, and has pole order strictly less than kφ(N) times the
pole order of j at every cusp. -/
theorem frickeCharacterPower_orders {k : ℕ} {χ : DirichletCharacter ℂ N}
    (f : cuspFormsWithCharacter k χ) (hf : f ≠ 0) (W : Place ℂ E) :
    (0 ≤ W.ord (jK N E) → 0 ≤ W.ord (frickeCharacterPower E (cuspToModFormCharSpace k χ.toUnitHom f)).val) ∧
    (W.ord (jK N E) < 0 → ((k*n : ℕ) : ℤ) * W.ord (jK N E) <
      W.ord (frickeCharacterPower E (cuspToModFormCharSpace k χ.toUnitHom f)).val) := by
  have hn : 0 < 12*n := Nat.mul_pos (by decide) Fintype.card_pos
  have hm : 12*n-1+1 = 12*n := by omega
  have hw : (k : ℤ) + ((12*n-1 : ℕ) : ℤ)*k = ((k*n : ℕ) : ℤ)*12 := by
    have he := congrArg (Nat.cast : ℕ → ℤ) hm
    push_cast at he ⊢
    linear_combination (k : ℤ) * he
  let F := CuspForm.mcast hw (f.val.mulModularForm ((f.val : ModularForm (Gamma1 N) k).pow (12*n-1)))
  have hF : ⇑F = ⇑f.val ^ (12*n) := by
    change ⇑f.val * ⇑((f.val : ModularForm (Gamma1 N) k).pow (12*n-1)) = _
    rw [ModularForm.coe_pow, ModularFormClass.coe_modularForm, ← pow_succ', hm]
  let A := cuspToModFormCharSpace k χ.toUnitHom f
  have hA : A ≠ 0 := fun h ↦ hf (cuspToModFormCharSpace_injective _ _ (h.trans (map_zero _).symm))
  have hx : (frickeCharacterPower E A).val ≠ 0 := fun h ↦ frickeCharacterPower_ne_zero E A hA (Subtype.ext h)
  apply fricke_cuspForm_orders E (k*n) F hx _ W
  rw [hF]
  simpa only [clearedCharacterPower, A, coe_cuspToModFormCharSpace,
    ModularFormClass.coe_modularForm] using represents_frickeCharacterPower E A

end WeightTwoCusps.CharacterDimension

