/-
Copyright (c) 2026 Anthropic, PBC. Released under the Apache 2.0 license.
The uniformizer argument is adapted from anthropics/fermats-last-theorem,
revision 6e837e75355538c7f80bab5b956861e86c4eacc2,
P2M/Sol/S_ModularCurve_LevelN_exists_place_analyticOrderAt_eq_mul_ord.lean.
See Dimension/FLT/LICENSE, NOTICE, and ATTRIBUTION_UPSTREAM.md.
-/
module

public import Dimension.FLT.P2M.Sol.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq
public import Dimension.FLT.P2M.Sol.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Tactic

/-! # Analytic orders of Fricke fractions

The order on analytic functions has value group a nonzero subgroup of ℤ. Its
positive generator is the factor relating analytic orders to normalized place
orders. The same uniformizer argument applies to the q-expansion at infinity.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.CharacterDimension
open UpperHalfPlane AlgebraicCurve ModularCurve.LevelN

private theorem exists_scale_place_order {K : Type*} [Field K] [Algebra ℂ K]
    (W : Place ℂ K) (v : Valuation K (WithZero (Multiplicative ℤ)))
    (hmem : ∀ x : K, x ∈ W.toValuationSubring ↔ v x ≤ 1) :
    ∃ e : ℕ, 0 < e ∧ ∀ x : K, x ≠ 0 → -(WithZero.log (v x)) = (e : ℤ) * W.ord x := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible W.toValuationSubring
  have hπ0 : (π : K) ≠ 0 := by
    intro h; exact hπ.ne_zero (Subtype.ext h)
  have hvπ0 : v (π : K) ≠ 0 := (Valuation.ne_zero_iff v).mpr hπ0
  have hvπle : v (π : K) ≤ 1 := (hmem _).mp π.2
  have hvπlt : v (π : K) < 1 := by
    rcases hvπle.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hπ.not_isUnit
      have hinv : (π : K)⁻¹ ∈ W.toValuationSubring := by
        rw [hmem, map_inv₀, h, inv_one]
      refine ⟨⟨π, ⟨(π : K)⁻¹, hinv⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
      · change (π : K) * (π : K)⁻¹ = 1; exact mul_inv_cancel₀ hπ0
      · change (π : K)⁻¹ * (π : K) = 1; exact inv_mul_cancel₀ hπ0

  have hlogπ : WithZero.log (v (π : K)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp hvπ0, WithZero.exp_zero]; exact hvπlt
  refine ⟨(-(WithZero.log (v (π : K)))).toNat, by omega, fun x hx0 => ?_⟩
  have he : (((-(WithZero.log (v (π : K)))).toNat : ℕ) : ℤ) = -(WithZero.log (v (π : K))) :=
    Int.toNat_of_nonneg (by omega)
  rw [he]
  obtain ⟨u, hux⟩ := W.exists_unit_mul_zpow hx0 hπ

  have hu0 : ((u : W.toValuationSubring) : K) ≠ 0 := by
    simp [ne_eq, ZeroMemClass.coe_eq_zero]
  have hvu : v ((u : W.toValuationSubring) : K) = 1 := by
    apply le_antisymm ((hmem _).mp (u : W.toValuationSubring).2)
    have hinv : v (((u⁻¹ : W.toValuationSubringˣ) : W.toValuationSubring) : K) ≤ 1 :=
      (hmem _).mp ((u⁻¹ : W.toValuationSubringˣ) : W.toValuationSubring).2
    have hprod : ((u : W.toValuationSubring) : K) *
        (((u⁻¹ : W.toValuationSubringˣ) : W.toValuationSubring) : K) = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
    have hvinv : v (((u⁻¹ : W.toValuationSubringˣ) : W.toValuationSubring) : K) =
        (v ((u : W.toValuationSubring) : K))⁻¹ := by
      have := congrArg v hprod
      rw [map_mul, map_one] at this
      exact eq_inv_of_mul_eq_one_right this
    rw [hvinv] at hinv
    have hpos : 0 < v ((u : W.toValuationSubring) : K) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hu0)
    exact (inv_le_one₀ hpos).mp hinv

  have hvx : v x = v ((u : W.toValuationSubring) : K) * v (π : K) ^ W.ord x := by
    conv_lhs => rw [hux]
    rw [map_mul, map_zpow₀]
  rw [hvx, hvu, one_mul, WithZero.log_zpow, smul_eq_mul]
  ring

variable (N : ℕ) [NeZero N] (K : Type*) [Field K] [Algebra ℂ K]
  [Algebra (ModularCurve.LevelN.ring N) K] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) K]
  [IsFractionRing (ModularCurve.LevelN.ring N) K]

omit [NeZero N] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) K] in
private theorem ord_fraction (W : Place ℂ K) (a b : ModularCurve.LevelN.ring N) (ha : a ≠ 0) (hb : b ≠ 0) :
    W.ord (algebraMap _ K a / algebraMap _ K b) = W.ord (algebraMap _ K a) - W.ord (algebraMap _ K b) := by
  have h₁ := (map_ne_zero_iff _ (IsFractionRing.injective (ModularCurve.LevelN.ring N) K)).mpr ha
  have h₂ := (map_ne_zero_iff _ (IsFractionRing.injective (ModularCurve.LevelN.ring N) K)).mpr hb
  rw [div_eq_mul_inv, W.ord_mul h₁ (inv_ne_zero h₂), W.ord_inv, sub_eq_add_neg]

open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces in
/-- At each interior lift, a single positive ramification factor compares the
meromorphic order of every nonzero Fricke fraction to its normalized valuation. -/
theorem exists_interior_frickeFraction_order (τ : ℍ) :
    ∃ e : ℕ, 0 < e ∧ ∀ a b : ModularCurve.LevelN.ring N, a ≠ 0 → b ≠ 0 →
      meromorphicOrderAt ((a.val / b.val) ∘ ofComplex) (τ : ℂ) =
        (((e : ℤ) * (analyticPlace N K τ).ord (algebraMap _ K a / algebraMap _ K b) : ℤ) : WithTop ℤ) := by
  obtain ⟨e, he, hlog⟩ := exists_scale_place_order (analyticPlace N K τ) (ordValuationK N K τ)
    (mem_analyticPlace_iff N K τ)
  have h (a : ModularCurve.LevelN.ring N) (ha : a ≠ 0) :
      meromorphicOrderAt (a.val ∘ ofComplex) (τ : ℂ) =
        (((e : ℤ) * (analyticPlace N K τ).ord (algebraMap _ K a) : ℤ) : WithTop ℤ) := by
    have ha' : a.val ≠ 0 := fun hz ↦ ha (Subtype.ext hz)
    have hv := hlog _ ((map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr ha)
    rw [ordValuationK_algebraMap, ordFun_of_ne_zero N τ ha', WithZero.log_exp, neg_neg] at hv
    change meromorphicOrderAt (ModularCurve.LevelN.AnalyticPlaces.ext a.val) (τ : ℂ) = _
    rw [(analyticAt_ext N a.2 τ).meromorphicOrderAt_eq, ← ordAt_cast N a.2 ha', ENat.map_natCast]
    exact_mod_cast hv
  refine ⟨e, he, fun a b ha hb ↦ ?_⟩
  rw [ord_fraction N K _ a b ha hb, mul_sub]
  change meromorphicOrderAt ((a.val ∘ ofComplex) / (b.val ∘ ofComplex)) (τ : ℂ) = _
  rw [meromorphicOrderAt_div (analyticAt_ext N a.2 τ).meromorphicAt
    (analyticAt_ext N b.2 τ).meromorphicAt, h a ha, h b hb]
  rfl

open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces in
/-- At infinity, the difference of the two analytic orders computed after
clearing poles by Δ is a positive multiple of the normalized algebraic order. -/
theorem exists_cusp_frickeFraction_order :
    ∃ e : ℕ, 0 < e ∧ ∀ a b : ModularCurve.LevelN.ring N, a ≠ 0 → b ≠ 0 →
      ordInf N a.val - ordInf N b.val =
        (e : ℤ) * (cuspPlace N K).ord (algebraMap _ K a / algebraMap _ K b) := by
  obtain ⟨e, he, hlog⟩ := exists_scale_place_order (cuspPlace N K) (ordValuationK N K)
    (mem_cuspPlace_iff N K)
  have h (a : ModularCurve.LevelN.ring N) (ha : a ≠ 0) :
      ordInf N a.val = (e : ℤ) * (cuspPlace N K).ord (algebraMap _ K a) := by
    have ha' : a.val ≠ 0 := fun hz ↦ ha (Subtype.ext hz)
    have hv := hlog _ ((map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr ha)
    rwa [ordValuationK_algebraMap, ordFun_of_ne_zero N ha', WithZero.log_exp, neg_neg] at hv
  exact ⟨e, he, fun a b ha hb ↦ by rw [ord_fraction N K _ a b ha hb, mul_sub, h a ha, h b hb]⟩

open Filter Topology

private theorem cuspFunction_div_eventuallyEq (w : ℝ) (f g : ℍ → ℂ) :
    cuspFunction w (f / g) =ᶠ[𝓝[≠] 0] cuspFunction w f / cuspFunction w g := by
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero w _ hq]

open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces in
private theorem meromorphicAt_fricke_cusp (a : ModularCurve.LevelN.ring N) (ha : a ≠ 0) :
    MeromorphicAt (cuspFunction N a.val) 0 ∧
      meromorphicOrderAt (cuspFunction N a.val) 0 = (ordInf N a.val : WithTop ℤ) := by
  have ha' : a.val ≠ 0 := fun hz ↦ ha (Subtype.ext hz)
  obtain ⟨m, hm⟩ := exists_isBoundedAtImInfty_mul_pow N a.property
  let d := ModularForm.discriminant ^ m
  have hcancel : a.val * d / d = a.val :=
    funext fun τ ↦ mul_div_cancel_right₀ _ (pow_ne_zero m (ModularForm.discriminant_ne_zero τ))
  have he := cuspFunction_div_eventuallyEq N (a.val * d) d
  rw [hcancel] at he
  have h₁ := good_of_PB N a.property hm
  have h₂ := (good_discriminant N).pow m
  have h₁m := (h₁.analyticAt (castN_pos N)).meromorphicAt
  have h₂m := (h₂.analyticAt (castN_pos N)).meromorphicAt
  refine ⟨(h₁m.div h₂m).congr he.symm, ?_⟩
  have hgood {F : ℍ → ℂ} (hF : Good N F) (h0 : F ≠ 0) :
      meromorphicOrderAt (cuspFunction N F) 0 = ((ordB N F : ℤ) : WithTop ℤ) := by
    rw [(hF.analyticAt (castN_pos N)).meromorphicOrderAt_eq, ← ordB_cast hF (castN_pos N) h0,
      ENat.map_natCast]
  rw [meromorphicOrderAt_congr he, meromorphicOrderAt_div h₁m h₂m,
    hgood h₁ ((mul_discriminant_pow_eq_zero_iff _ _).not.mpr ha'), hgood h₂ (discriminant_pow_ne_zero m),
    ordInf_eq N a.property ha' hm, ordAux]
  change ((ordB N (a.val * d) : ℤ) : WithTop ℤ) -
      ((ordB N (ModularForm.discriminant ^ m) : ℤ) : WithTop ℤ) = _
  rw [ordB_discriminant_pow]
  push_cast
  rfl

open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces in
/-- The normalized place over infinity measures the actual meromorphic order
of the q-expansion of every nonzero Fricke fraction, including fractions with poles. -/
theorem exists_qOrder_frickeFraction :
    ∃ e : ℕ, 0 < e ∧ ∀ a b : ModularCurve.LevelN.ring N, a ≠ 0 → b ≠ 0 →
      meromorphicOrderAt (cuspFunction N (a.val / b.val)) 0 =
        (((e : ℤ) * (cuspPlace N K).ord (algebraMap _ K a / algebraMap _ K b) : ℤ) : WithTop ℤ) := by
  obtain ⟨e, he, h⟩ := exists_cusp_frickeFraction_order N K
  refine ⟨e, he, fun a b ha hb ↦ ?_⟩
  obtain ⟨hma, hoa⟩ := meromorphicAt_fricke_cusp N a ha
  obtain ⟨hmb, hob⟩ := meromorphicAt_fricke_cusp N b hb
  rw [meromorphicOrderAt_congr (cuspFunction_div_eventuallyEq N a.val b.val),
    meromorphicOrderAt_div hma hmb, hoa, hob, ← h a b ha hb]
  rfl

end WeightTwoCusps.CharacterDimension
