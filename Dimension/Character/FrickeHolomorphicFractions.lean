module

public import Dimension.Character.FrickeFixedFractions
public import Dimension.Character.CharacterDivisor
public import Dimension.Character.FrickePlacesBounds
import Mathlib.Tactic

/-! # Holomorphic modular numerators for elements of the Γ₀ function field

A single discriminant power clears the poles at every cusp of both terms of
an invariant fraction. The resulting pair consists of holomorphic modular
forms on Γ₀(N) of the same weight.
-/

@[expose] public noncomputable section
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open scoped P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN.HolDiff
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces
open P2MW.S_WLight_levelOne_hauptmodul_package.WLight (discPowForm discPowForm_coe)

namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]
local notation "R" => ModularCurve.LevelN.ring N

include E in
private theorem exists_common_pole_bound (a : R) : ∃ m : ℕ, ∀ γ : SL(2, ℤ),
    IsBoundedAtImInfty ((ρHom N γ a).val * ModularForm.discriminant ^ m) := by
  classical
  let H := (ρHom N).range
  let extend : (R ≃ₐ[ℂ] R) →* (E ≃ₐ[ℂ] E) := IsFractionRing.fieldEquivOfAlgEquivHom ℂ E
  let i (g : H) : (σHom N E).range := ⟨extend g.val, by
    obtain ⟨γ,hγ⟩ := g.property
    exact ⟨γ, congrArg extend hγ⟩⟩
  have := finite_range N E
  have : Finite H := Finite.of_injective i (fun _ _ heq ↦ Subtype.ext
    (IsFractionRing.fieldEquivOfAlgEquivHom_injective ℂ R ℂ E (congrArg Subtype.val heq)))
  let := Fintype.ofFinite H
  choose m hm using fun g : H ↦ exists_isBoundedAtImInfty_mul_pow N (g.val a).property
  refine ⟨Finset.univ.sup m, fun γ ↦ ?_⟩
  let g : H := ⟨ρHom N γ, γ, rfl⟩
  exact P2MW.S_WLight_levelOne_hauptmodul_package.WLight.IsBoundedAtImInfty.mul_discPow_mono
    (Finset.le_sup (f := m) (Finset.mem_univ g)) (hm g)

private theorem slash_cleared_ring (a : R) (m : ℕ) (γ : SL(2, ℤ)) :
    (a.val * ModularForm.discriminant ^ m) ∣[(12*m : ℤ)] γ =
      (ρHom N γ⁻¹ a).val * ModularForm.discriminant ^ m := by
  have hD : ⇑(discPowForm m) ∣[(12*m : ℤ)] γ = ⇑(discPowForm m) :=
    (discPowForm m).slash_action_eq' _ ⟨γ,rfl⟩
  rw [discPowForm_coe] at hD
  change (ModularForm.discriminant ^ m) ∣[(12*m : ℤ)] γ = ModularForm.discriminant ^ m at hD
  have h := ModularForm.mul_slash_SL2 0 (12*m) γ a.val (ModularForm.discriminant ^ m)
  rw [zero_add, hD] at h
  rw [h]
  congr 1
  funext τ
  simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, coe_ρHom_apply, inv_inv]

private def clearedRingForm (a : R) (m : ℕ) (ha : ∀ γ : Gamma0 N, ρHom N γ a = a)
    (hb : ∀ γ : SL(2, ℤ), IsBoundedAtImInfty ((ρHom N γ a).val * ModularForm.discriminant ^ m)) :
    ModularForm (Gamma0 N) (12*m : ℤ) where
  toFun := a.val * ModularForm.discriminant ^ m
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    change (a.val * ModularForm.discriminant ^ m) ∣[(12*m : ℤ)] γ = _
    rw [slash_cleared_ring, show ρHom N γ⁻¹ a = a from ha ⟨γ⁻¹, (Gamma0 N).inv_mem hγ⟩]
  holo' := (mdifferentiable_of_mem N a.property).mul (CuspForm.discriminant.holo'.pow m)
  bdd_at_cusps' := by
    intro cc hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))).mpr
    intro γ _
    change IsBoundedAtImInfty ((a.val * ModularForm.discriminant ^ m) ∣[(12*m : ℤ)] γ)
    rw [slash_cleared_ring]
    exact hb γ⁻¹

/-- Every element of the fixed field comes from a quotient of holomorphic
forms of the same weight on Γ₀(N), including at levels with elliptic points. -/
theorem exists_gamma0_holomorphic_fraction (x : gamma0FrickeField N E) :
    ∃ (m : ℕ) (P Q : ModularForm (Gamma0 N) (12*m : ℤ)), Q ≠ 0 ∧
      RepresentsFricke N E (⇑P / ⇑Q) x.val := by
  obtain ⟨a,b,hb,hx,hab⟩ := exists_gamma0_fixed_fraction E x
  obtain ⟨i,hi⟩ := exists_common_pole_bound E a
  obtain ⟨j,hj⟩ := exists_common_pole_bound E b
  let m := max i j
  let P := clearedRingForm a m (fun γ ↦ (hab γ).1) (fun γ ↦
    P2MW.S_WLight_levelOne_hauptmodul_package.WLight.IsBoundedAtImInfty.mul_discPow_mono
      (le_max_left i j) (hi γ))
  let Q := clearedRingForm b m (fun γ ↦ (hab γ).2) (fun γ ↦
    P2MW.S_WLight_levelOne_hauptmodul_package.WLight.IsBoundedAtImInfty.mul_discPow_mono
      (le_max_right i j) (hj γ))
  have hbE := (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hb
  refine ⟨m,P,Q,?_, a*b,b^2,pow_ne_zero _ hb,?_,?_⟩
  · intro h
    apply hb
    apply Subtype.ext
    funext τ
    have hz := DFunLike.congr_fun h τ
    change b.val τ * ModularForm.discriminant τ ^ m = 0 at hz
    exact (mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ (ModularForm.discriminant_ne_zero _))
  · funext τ
    change (a.val τ * _ / (b.val τ * ModularForm.discriminant τ ^ m)) * b.val τ ^ 2 =
      a.val τ * b.val τ
    by_cases hz : b.val τ = 0
    · simp [hz]
    · field_simp [hz, ModularForm.discriminant_ne_zero, Pi.pow_apply]
      rfl
  · rw [map_pow, map_mul, eq_div_iff (pow_ne_zero _ hbE), pow_two, ← mul_assoc, hx]

/-- Restriction to Γ₁ regards a Γ₀ form as a form with principal character. -/
def gamma0TrivialCharForm {k : ℤ} (F : ModularForm (Gamma0 N) k) :
    modFormCharSpace k (1 : DirichletCharacter ℂ N).toUnitHom :=
  ⟨ModularForm.restrict (Gamma1_map_le_Gamma0_map N) F, by
    have hc : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by ext; simp
    rw [hc]
    exact TauCeti.restrict_mem_modFormCharSpace_one F⟩

/-- In every fixed-field fraction, the numerator and denominator may be
chosen in the same principal-character modular form space. -/
theorem exists_frickeRatioMap_trivial (x : gamma0FrickeField N E) :
    ∃ (d : ℕ) (P Q : ModularForm (Gamma0 N) (d : ℤ)) (hQ : gamma0TrivialCharForm Q ≠ 0),
      frickeRatioMap E (gamma0TrivialCharForm Q) hQ (gamma0TrivialCharForm P) = x := by
  obtain ⟨m,P,Q,hQ,h⟩ := exists_gamma0_holomorphic_fraction E x
  have hw : (12*(m : ℤ)) = ((12*m : ℕ) : ℤ) := by simp
  let F (G : ModularForm (Gamma0 N) (12*m : ℤ)) := gamma0TrivialCharForm (ModularForm.mcast hw G)
  have hF (G : ModularForm (Gamma0 N) (12*m : ℤ)) : ⇑(F G).val = ⇑G :=
    ModularForm.coe_mcast hw G rfl
  have hq : F Q ≠ 0 := by
    intro hz
    apply hQ
    apply DFunLike.coe_injective
    rw [← hF, hz]
    rfl
  refine ⟨12*m, ModularForm.mcast hw P, ModularForm.mcast hw Q, hq, Subtype.ext ?_⟩
  apply (represents_frickeRatioMap E (F Q) hq (F P)).unique
  change RepresentsFricke N E (⇑(F P).val / ⇑(F Q).val) x.val
  rwa [hF, hF]

theorem frickeRatioMap_eq_of_cross_mul {k w : ℕ} {χ : DirichletCharacter ℂ N}
    (A f : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (P Q : ModularForm (Gamma0 N) (w : ℤ)) (hQ : gamma0TrivialCharForm Q ≠ 0)
    (h : ∀ τ, f.val τ * Q τ = A.val τ * P τ) :
    frickeRatioMap E A hA f = frickeRatioMap E (gamma0TrivialCharForm Q) hQ (gamma0TrivialCharForm P) := by
  apply Subtype.ext
  apply (represents_frickeRatioMap E A hA f).eq_of_agree
    (represents_frickeRatioMap E (gamma0TrivialCharForm Q) hQ (gamma0TrivialCharForm P))
    (A.val.holo'.mul Q.holo')
  · intro hz
    rcases (UpperHalfPlane.mul_eq_zero_iff A.val.holo' Q.holo').mp hz with ha | hq
    · exact hA (Subtype.ext (DFunLike.coe_injective ha))
    · exact hQ (Subtype.ext (DFunLike.coe_injective hq))
  · intro τ hτ
    change A.val τ * Q τ ≠ 0 at hτ
    change f.val τ / A.val τ = P τ / Q τ
    rw [div_eq_div_iff (left_ne_zero_of_mul hτ) (right_ne_zero_of_mul hτ), mul_comm (P τ)]
    exact h τ

end WeightTwoCusps.CharacterDimension
