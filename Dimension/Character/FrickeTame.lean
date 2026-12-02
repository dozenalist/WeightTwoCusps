/-
Copyright (c) 2026 Anthropic, PBC. Released under the Apache 2.0 license.
The local coefficient calculation is adapted from anthropics/fermats-last-theorem,
revision 6e837e75355538c7f80bab5b956861e86c4eacc2, proof modules
S_AlgebraicCurve_Place_ordDiff_D_eq_ord_sub_algebraMap_sub_one_of_cast_natAbs_ne_zero and
S_AlgebraicCurve_Place_ord_add_eq_of_lt. See Dimension/FLT/LICENSE and NOTICE.
-/
module

public import Dimension.Character.FrickeGenus
import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_Place_ord_diffCoeff_D_nonneg_of_isSeparable
import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_Place_exists_restrict_eq
import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_Place_D_ne_zero_of_ord_eq_one
import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_Place_mem_of_ord_nonneg
import Mathlib.Tactic.LinearCombination

/-! # Regular differentials under finite extensions in characteristic zero

At a place of ramification index e the derivative of the base uniformizer
has order e−1. Consequently a differential is regular downstairs exactly
when its pullback is regular upstairs.
-/

@[expose] public noncomputable section
open AlgebraicCurve KaehlerDifferential

namespace WeightTwoCusps.CharacterDimension

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem ord_add_eq_of_lt (v : Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : v.ord f < v.ord g) : v.ord (f + g) = v.ord f := by
  have hval : v.adicValuation g < v.adicValuation f := by
    have hf' := v.adicValuation_ne_zero hf
    have hg' := v.adicValuation_ne_zero hg
    rw [← WithZero.log_lt_log hg' hf']
    unfold Place.ord at h
    omega
  unfold Place.ord
  rw [Valuation.map_add_eq_of_lt_left _ hval]


private theorem ord_algebraMap_eq_zero (w : Place K F) {c : K} (hc : c ≠ 0) :
    w.ord (algebraMap K F c) = 0 := by
  have hne : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  have h1 : 0 ≤ w.ord (algebraMap K F c) :=
    w.ord_nonneg_of_mem (w.algebraMap_mem' c)
  have h2 : 0 ≤ w.ord (algebraMap K F c)⁻¹ := by
    rw [show (algebraMap K F c)⁻¹ = algebraMap K F c⁻¹ from (map_inv₀ _ c).symm]
    exact w.ord_nonneg_of_mem (w.algebraMap_mem' c⁻¹)
  rw [Place.ord_inv] at h2
  omega


variable [PerfectField K]

/-- At a place of tame positive order, differentiation lowers the order by exactly one. -/
theorem exists_dCoeff_of_pos_order (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (w : Place K F) {s : F} {e : ℕ} (hepos : 0 < e) (hords : w.ord s = (e : ℤ))
    (he : ((e : ℕ) : K) ≠ 0) :
    ∃ g₀ : F, g₀ ≠ 0 ∧ D K F s = g₀ • D K F w.uniformizer ∧ w.ord g₀ = (e : ℤ) - 1 := by
  classical
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Place.ord_zero] at hords
    omega
  set u := w.uniformizer with hudef
  have hu1 : w.ord u = 1 := w.ord_uniformizer
  have hune : u ≠ 0 := by
    intro h0
    rw [h0, Place.ord_zero] at hu1
    exact one_ne_zero hu1.symm
  have hupow : u ^ (e : ℕ) ≠ 0 := pow_ne_zero _ hune
  have hordupow : w.ord (u ^ (e : ℕ)) = (e : ℤ) := by
    rw [show u ^ (e : ℕ) = u ^ ((e : ℕ) : ℤ) from (zpow_natCast u e).symm,
      Place.ord_zpow, hu1, mul_one]
  set c : F := s / u ^ (e : ℕ) with hcdef
  have hcne : c ≠ 0 := div_ne_zero hsne hupow
  have hordc : w.ord c = 0 := by
    rw [hcdef, div_eq_mul_inv, w.ord_mul hsne (inv_ne_zero hupow), Place.ord_inv,
      hordupow, hords]
    ring
  have hs_eq : s = c * u ^ (e : ℕ) := (div_mul_cancel₀ s hupow).symm
  have heF : ((e : ℕ) : F) ≠ 0 := by
    rw [show ((e : ℕ) : F) = algebraMap K F ((e : ℕ) : K) from (map_natCast _ e).symm]
    exact (map_ne_zero _).mpr he
  have hordeF : w.ord ((e : ℕ) : F) = 0 := by
    rw [show ((e : ℕ) : F) = algebraMap K F ((e : ℕ) : K) from (map_natCast _ e).symm]
    exact ord_algebraMap_eq_zero w he
  have htr : Transcendental K u := w.transcendental_of_ord_ne_zero (by rw [hu1]; exact one_ne_zero)
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsSeparable (IntermediateField.adjoin K ({u} : Set F)) F :=
    Place.isSeparable_adjoin_of_ord_eq_one x w hu1
  have hDu : D K F u ≠ 0 := KaehlerDifferential.D_ne_zero_of_transcendental K u htr
  set cv := Place.diffCoeff u (D K F c) with hcvdef
  have hDc : D K F c = cv • D K F u :=
    (Place.diffCoeff_smul_D_of_ord_eq_one x w hu1 (D K F c)).symm
  have hcv0 : 0 ≤ w.ord cv :=
    Place.ord_diffCoeff_D_nonneg_of_isSeparable x w hu1 (le_of_eq hordc.symm)
  have hD : D K F s = (c * ((e : ℕ) : F) * u ^ ((e : ℕ) - 1) + u ^ (e : ℕ) * cv) • D K F u := by
    conv_lhs => rw [hs_eq]
    rw [Derivation.leibniz, Derivation.leibniz_pow, hDc]
    rw [← Nat.cast_smul_eq_nsmul F e (u ^ ((e : ℕ) - 1) • D K F u)]
    rw [smul_smul, smul_smul, smul_smul, ← add_smul]
  have hmne : c * ((e : ℕ) : F) * u ^ ((e : ℕ) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hcne heF) (pow_ne_zero _ hune)
  have hordmain : w.ord (c * ((e : ℕ) : F) * u ^ ((e : ℕ) - 1)) = (e : ℤ) - 1 := by
    rw [w.ord_mul (mul_ne_zero hcne heF) (pow_ne_zero _ hune),
      w.ord_mul hcne heF, hordc, hordeF,
      show u ^ ((e : ℕ) - 1) = u ^ (((e : ℕ) - 1 : ℕ) : ℤ) from (zpow_natCast u _).symm,
      Place.ord_zpow, hu1, mul_one]
    have : (((e : ℕ) - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by omega
    omega
  refine ⟨c * ((e : ℕ) : F) * u ^ ((e : ℕ) - 1) + u ^ (e : ℕ) * cv, ?_, hD, ?_⟩
  · by_cases hcv : cv = 0
    · rw [hcv, mul_zero, add_zero]
      exact hmne
    · intro h0
      have h1 : c * ((e : ℕ) : F) * u ^ ((e : ℕ) - 1) = -(u ^ (e : ℕ) * cv) := by
        linear_combination h0
      have h2 : w.ord (c * ((e : ℕ) : F) * u ^ ((e : ℕ) - 1))
          = w.ord (u ^ (e : ℕ) * cv) := by
        rw [h1, show -(u ^ (e : ℕ) * cv) = (-1 : F) * (u ^ (e : ℕ) * cv) by ring,
          w.ord_mul (by norm_num) (mul_ne_zero hupow hcv),
          show w.ord (-1 : F) = 0 from by
            rw [show (-1 : F) = algebraMap K F (-1) from by rw [map_neg, map_one]]
            exact ord_algebraMap_eq_zero w (by norm_num), zero_add]
      rw [hordmain, w.ord_mul hupow hcv, hordupow] at h2
      omega
  · by_cases hcv : cv = 0
    · rw [hcv, mul_zero, add_zero, hordmain]
    · have hord2 : w.ord (u ^ (e : ℕ) * cv) = (e : ℤ) + w.ord cv := by
        rw [w.ord_mul hupow hcv, hordupow]
      have hlt : w.ord (c * ((e : ℕ) : F) * u ^ ((e : ℕ) - 1))
          < w.ord (u ^ (e : ℕ) * cv) := by
        rw [hordmain, hord2]
        omega
      rw [ord_add_eq_of_lt w hmne (mul_ne_zero hupow hcv) hlt, hordmain]



section Pullback

variable {B T : Type*} [Field B] [Field T] [Algebra ℂ B] [Algebra ℂ T] [Algebra B T]
  [IsScalarTower ℂ B T] [FiniteDimensional B T]

private def regularAt (w : Place ℂ T) (ω : Ω[T⁄ℂ]) :=
  ∃ f ∈ w.toValuationSubring, ω = f • w.dCoord

private theorem regularAt_smul_iff (w : Place ℂ T) (hD : w.dCoord ≠ 0) (f : T) :
    regularAt w (f • w.dCoord) ↔ f ∈ w.toValuationSubring := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact (smul_left_injective T hD h) ▸ hg
  · intro hf
    exact ⟨f, hf, rfl⟩

private theorem regularAt_map_iff (x : B) (y : T)
    [FiniteDimensional (IntermediateField.adjoin ℂ {x}) B]
    [FiniteDimensional (IntermediateField.adjoin ℂ {y}) T]
    (w : Place ℂ T) (ω : Ω[B⁄ℂ]) :
    regularAt w (KaehlerDifferential.map ℂ ℂ B T ω) ↔ regularAt (w.restrict B) ω := by
  let v := w.restrict B
  let e := w.ramificationIndex B
  have he : 0 < e := w.ramificationIndex_pos (F := B)
  have hπ : w.ord (algebraMap B T v.uniformizer) = (e : ℤ) := by
    rw [w.ord_restrict]
    change (e : ℤ) * v.ord v.uniformizer = _
    rw [v.ord_uniformizer, mul_one]
  obtain ⟨g, hg, hD, hord⟩ := exists_dCoeff_of_pos_order y w he hπ (Nat.cast_ne_zero.mpr he.ne')
  let f := Place.diffCoeff v.uniformizer ω
  have hω : f • v.dCoord = ω := Place.diffCoeff_smul_D_of_ord_eq_one x v v.ord_uniformizer ω
  have hpb : KaehlerDifferential.map ℂ ℂ B T ω = (algebraMap B T f * g) • w.dCoord := by
    conv_lhs => rw [← hω]
    rw [map_smul, Place.dCoord, KaehlerDifferential.map_D, hD, ← algebraMap_smul T f, smul_smul]
    rfl
  rw [hpb, regularAt_smul_iff w (Place.D_ne_zero_of_ord_eq_one y w w.ord_uniformizer),
    ← hω, regularAt_smul_iff v (Place.D_ne_zero_of_ord_eq_one x v v.ord_uniformizer)]
  by_cases hf : f = 0
  · simp [hf]
  have hfT : algebraMap B T f ≠ 0 := (map_ne_zero _).mpr hf
  have horder : w.ord (algebraMap B T f * g) = (e : ℤ) * v.ord f + e - 1 := by
    rw [w.ord_mul hfT hg, w.ord_restrict, hord]
    change (e : ℤ) * v.ord f + (e - 1) = _
    ring
  constructor
  · intro hr
    apply v.mem_of_ord_nonneg hf
    have h := w.ord_nonneg_of_mem hr
    rw [horder] at h
    by_contra! hn
    have hn' : v.ord f ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left hn' (Int.natCast_nonneg e)
    omega
  · intro hr
    apply w.mem_of_ord_nonneg (mul_ne_zero hfT hg)
    rw [horder]
    have := mul_nonneg (Int.natCast_nonneg e) (v.ord_nonneg_of_mem hr)
    omega

/-- A differential on a characteristic-zero function field is regular if and
only if its pullback to a finite cover is regular. -/
theorem pullback_mem_regularDifferentials_iff (x : B) (y : T)
    [FiniteDimensional (IntermediateField.adjoin ℂ {x}) B]
    [FiniteDimensional (IntermediateField.adjoin ℂ {y}) T]
    (ω : Ω[B⁄ℂ]) :
    KaehlerDifferential.map ℂ ℂ B T ω ∈ regularDifferentials ℂ T ↔
      ω ∈ regularDifferentials ℂ B := by
  letI : CharZero B := charZero_of_injective_algebraMap (algebraMap ℂ B).injective
  constructor
  · intro h v
    obtain ⟨w, rfl⟩ := Place.exists_restrict_eq (M := T) v
    exact (regularAt_map_iff x y w ω).mp (h w)
  · intro h w
    exact (regularAt_map_iff x y w ω).mpr (h (w.restrict B))

end Pullback

end WeightTwoCusps.CharacterDimension
