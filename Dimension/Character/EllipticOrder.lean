module

public import Dimension.Character.Space
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Tactic

/-! # Vanishing orders at elliptic fixed points with character -/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm Topology
open CongruenceSubgroup UpperHalfPlane Filter Matrix.SpecialLinearGroup

namespace WeightTwoCusps.CharacterDimension

/-- Comparing the first nonzero Taylor coefficients in `F(G(z)) = D(z) F(z)`
at a fixed point gives the action on the leading term. -/
private theorem leading_term_transform {F G D : ℂ → ℂ} {p l : ℂ} (hp : G p = p)
    (hg : HasDerivAt G l p) (hf : AnalyticAt ℂ F p) (hfin : analyticOrderAt F p ≠ ⊤)
    (hd : ContinuousAt D p) (h : ∀ᶠ z in 𝓝 p, F (G z) = D z * F z) :
    l ^ analyticOrderNatAt F p = D p := by
  let m := analyticOrderNatAt F p
  obtain ⟨a, ha, ha₀, he⟩ := (hf.analyticOrderNatAt_eq_iff hfin (n := m)).mp rfl
  simp only [smul_eq_mul] at he
  have ht : Tendsto G (𝓝[≠] p) (𝓝 p) := by
    simpa only [hp] using hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
  have hq : Tendsto (fun z ↦ (G z - p) / (z - p)) (𝓝[≠] p) (𝓝 l) := by
    have hsl : slope G p = fun z ↦ (G z - p) / (z - p) := funext fun z ↦ by rw [slope_def_field, hp]
    rw [← hsl]
    exact hg.tendsto_slope
  have heq : (fun z ↦ ((G z - p) / (z - p)) ^ m * a (G z)) =ᶠ[𝓝[≠] p] fun z ↦ D z * a z := by
    filter_upwards [self_mem_nhdsWithin, ht.eventually he, he.filter_mono nhdsWithin_le_nhds,
      h.filter_mono nhdsWithin_le_nhds] with z hz hG hF hD
    have hzp : z - p ≠ 0 := sub_ne_zero.mpr hz
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero m hzp), ← hG, hD, hF]
    ring
  have hleft := ((hq.pow m).mul (ha.continuousAt.tendsto.comp ht)).congr' heq
  have hright := (hd.mul ha.continuousAt).tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
  exact mul_right_cancel₀ ha₀ (tendsto_nhds_unique hleft hright)

/-- At any elliptic fixed point the first nonzero Taylor coefficient transforms
by the `m`-th power of `γ'(τ)`. Here `m` is the actual order of the analytic cusp form. -/
theorem elliptic_mod_character_order {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {k : ℤ}
    (f : modFormCharSpace k χ.toUnitHom) (hf : (⇑f.val : ℍ → ℂ) ≠ 0) (γ : Gamma0 N) (τ : ℍ)
    (hτ : (γ : SL(2, ℤ)) • τ = τ) :
    let j := denom (mapGL ℝ (γ : SL(2, ℤ))) τ
    (1 / j ^ 2) ^ analyticOrderNatAt (⇑f.val ∘ ofComplex) (τ : ℂ) = χ (Gamma0Map N γ) * j ^ k := by
  let A := mapGL ℝ (γ : SL(2, ℤ))
  let F : ℂ → ℂ := ⇑f.val ∘ ofComplex
  let G (z : ℂ) : ℂ := (A • ofComplex z : ℍ)
  let D (z : ℂ) := χ (Gamma0Map N γ) * denom A z ^ k
  have hdet : (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, show A.det = 1 from det_mapGL .., Units.val_one]
  have hfix : G τ = τ := by
    change ((A • ofComplex (τ : ℂ) : ℍ) : ℂ) = _
    rw [ofComplex_apply]
    exact congrArg UpperHalfPlane.coe hτ
  have hder : HasDerivAt G (1 / denom A τ ^ 2) (τ : ℂ) := by
    simpa only [hdet, Complex.ofReal_one, G] using
      (UpperHalfPlane.hasStrictDerivAt_smul (g := A) (by rw [hdet]; norm_num) τ).hasDerivAt
  have hfinite : analyticOrderAt F (τ : ℂ) ≠ ⊤ := by
    intro ht
    have hz := (continuous_coe.continuousAt (x := τ)).tendsto.eventually (analyticOrderAt_eq_top.mp ht)
    have hv : ∀ᶠ z in 𝓝 τ, f.val z = 0 := by simpa only [F, Function.comp_apply, ofComplex_apply] using hz
    exact hf (UpperHalfPlane.eq_zero_of_frequently f.val.holo' (hv.filter_mono nhdsWithin_le_nhds).frequently)
  have hD : ContinuousAt D (τ : ℂ) := by
    exact continuousAt_const.mul (hasDerivAt_denom_zpow A k τ).continuousAt
  apply leading_term_transform hfix hder (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex f.val.holo' τ.im_pos) hfinite hD
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
  let w : ℍ := ⟨z, hz⟩
  have hv := congrFun ((mem_modFormCharSpace_iff_nebentypus _ _ _).mp f.property γ) w
  change ((⇑f.val ∣[k] (γ : SL(2, ℤ))) w) = (χ (Gamma0Map N γ) • ⇑f.val) w at hv
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul, zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero _ (denom_ne_zero _ _))] at hv
  change f.val (ofComplex ((A • ofComplex z : ℍ) : ℂ)) = D z * f.val (ofComplex z)
  rw [ofComplex_apply, ofComplex_apply_of_im_pos hz]
  change f.val ((γ : SL(2, ℤ)) • w) = χ (Gamma0Map N γ) * denom A w ^ k * f.val w
  rw [hv]
  rw [TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  dsimp only [A]
  ring

theorem elliptic_character_order {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {k : ℤ}
    (f : cuspFormsWithCharacter k χ) (hf : (⇑f.val : ℍ → ℂ) ≠ 0) (γ : Gamma0 N) (τ : ℍ)
    (hτ : (γ : SL(2, ℤ)) • τ = τ) :
    let j := denom (mapGL ℝ (γ : SL(2, ℤ))) τ
    (1 / j ^ 2) ^ analyticOrderNatAt (⇑f.val ∘ ofComplex) (τ : ℂ) = χ (Gamma0Map N γ) * j ^ k := by
  simpa only [coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] using
    elliptic_mod_character_order (cuspToModFormCharSpace k χ.toUnitHom f)
      (by simpa only [coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] using hf) γ τ hτ

end WeightTwoCusps.CharacterDimension
