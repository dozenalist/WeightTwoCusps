module

public import Eisenstein.TorsionNormalized
public import Eisenstein.Bernoulli
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Finite cusp values of regularized weight-two torsion forms -/

@[expose] public noncomputable section

open Filter UpperHalfPlane Matrix Matrix.SpecialLinearGroup ModularForm
open scoped MatrixGroups Topology

namespace WeightTwoCusps.Eisenstein

variable {N : ℕ} [NeZero N]

/-- Algebraic part of the vertical row of residue b. -/
def torsionVerticalBernoulli (b : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ∑ a : ZMod N, ZMod.dft (fun x ↦ if x = b then (1 : ℂ) else 0) a *
    (((Polynomial.bernoulli 2).eval (residueFraction a) : ℚ) : ℂ)

/-- Weight-two vertical row, including its period factor. -/
def torsionVerticalValue (b : ZMod N) : ℂ :=
  (-(2 * Real.pi * Complex.I)^2 / 2) * torsionVerticalBernoulli b

private theorem row_zero (b : ℤ) (z : ℍ) :
    torsionWeightTwoRow N 0 b z = torsionVerticalValue (b : ZMod N) := by
  let W (x : ZMod N) : ℂ := if x = (b : ZMod N) then 1 else 0
  have h : (∑' d : ℤ, W d * (d : ℂ)^(-(2 : ℤ))) = torsionVerticalValue (b : ZMod N) := by
    simpa [torsionVerticalValue, torsionVerticalBernoulli, W] using
      periodicConstantRow (k := 2) (by decide) W
  refine Eq.trans ?_ h
  let e (d : ℤ) : ℤ := N*d + b
  have he : Function.Injective e := fun _ _ h ↦ mul_left_cancel₀
    (Int.natCast_ne_zero.mpr (NeZero.ne N)) (add_right_cancel h)
  have hs : Function.support (fun d : ℤ ↦ W d * (d : ℂ)^(-(2 : ℤ))) ⊆ Set.range e := by
    intro d hd
    by_contra hn
    have hne : (d : ZMod N) ≠ (b : ZMod N) := by
      intro heq
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b d N).mp heq.symm
      exact hn ⟨c, by dsimp [e]; omega⟩
    exact hd (by simp [W, hne])
  rw [← he.tsum_eq hs]
  apply tsum_congr
  intro d
  simp [_root_.EisensteinSeries.eisSummand, e, W]

private theorem row_pos_limit {c : ℤ} (hc : 0 < c) (b : ℤ) :
    Tendsto (torsionWeightTwoRow N c b) atImInfty (𝓝 0) := by
  let w (z : ℍ) : ℍ := ⟨(c : ℂ)*z + b, by simpa using mul_pos (Int.cast_pos.mpr hc) z.2⟩
  have hw : Tendsto w atImInfty atImInfty := by
    apply tendsto_comap_iff.mpr
    change Tendsto (fun z : ℍ ↦ (w z).im) atImInfty atTop
    apply tendsto_atTop.mpr
    intro x
    apply (atImInfty_mem _).mpr
    refine ⟨x / c, fun z hz ↦ ?_⟩
    simpa [w, mul_comm] using (div_le_iff₀ (Int.cast_pos.mpr hc : 0 < (c : ℝ))).mp hz
  have hq := (qParam_tendsto_atImInfty (Nat.cast_pos.mpr (NeZero.pos N))).comp hw
  let q (z : ℍ) := Function.Periodic.qParam (N : ℝ) ((c : ℂ)*z + b)
  change Tendsto q atImInfty (𝓝 0) at hq
  have hh := (hq.div ((tendsto_const_nhds.sub hq).pow 2) (by norm_num : ((1:ℂ)-0)^2 ≠ 0)).const_mul
    ((N : ℂ)⁻¹^2 * (-2 * Real.pi * Complex.I)^2)
  have hlim : Tendsto (fun z : ℍ ↦ (N : ℂ)⁻¹^2 * (-2 * Real.pi * Complex.I)^2 *
      (q z / (1-q z)^2)) atImInfty (𝓝 0) := by
    simpa only [Pi.div_apply, sub_zero, one_pow, zero_div, mul_zero] using hh
  exact hlim.congr (fun z ↦ (torsionWeightTwoRow_pos N hc b z).symm)

theorem torsionWeightTwoRow_limit (c b : ℤ) : Tendsto (torsionWeightTwoRow N c b) atImInfty
    (𝓝 (if c = 0 then torsionVerticalValue (b : ZMod N) else 0)) := by
  rcases lt_trichotomy c 0 with hn | rfl | hp
  · simp only [hn.ne, ↓reduceIte]
    exact (row_pos_limit (N := N) (neg_pos.mpr hn) (-b)).congr
      (fun z ↦ torsionWeightTwoRow_neg N c b z)
  · simp only [ite_true, funext (row_zero (N := N) b)]
    exact tendsto_const_nhds
  · simpa only [hp.ne', ↓reduceIte] using row_pos_limit (N := N) hp b

/-- Constant at infinity of the regularized form for a single torsion point. -/
def torsionPointValue (a : Fin 2 → ZMod N) : ℂ :=
  (if a 0 = 0 then torsionVerticalValue (a 1) else 0) - torsionVerticalValue (0 : ZMod N)

def torsionPointBernoulli (a : Fin 2 → ZMod N) : ℂ :=
  (if a 0 = 0 then torsionVerticalBernoulli (a 1) else 0) -
    torsionVerticalBernoulli (0 : ZMod N)

private theorem pointValue_eq (a : Fin 2 → ZMod N) : torsionPointValue a =
    (-(2 * Real.pi * Complex.I)^2 / 2) * torsionPointBernoulli a := by
  by_cases h : a 0 = 0 <;> simp [torsionPointValue, torsionPointBernoulli, h,
    torsionVerticalValue, mul_sub]

theorem torsionWeightTwo_limit (a : Fin 2 → ZMod N) :
    Tendsto (torsionWeightTwo N (liftTorsion a)) atImInfty (𝓝 (torsionPointValue a)) := by
  obtain ⟨g, hg, hg'⟩ := torsionWeightTwoRow_majorant N (liftTorsion a 1)
  obtain ⟨h, hh, hh'⟩ := torsionWeightTwoRow_majorant N 0
  have hi : Function.Injective (fun c : ℤ ↦ (N : ℤ)*c) :=
    mul_right_injective₀ (Int.natCast_ne_zero.mpr (NeZero.ne N))
  have hsum := (hg.comp_injective ((add_left_injective (liftTorsion a 0)).comp hi)).add
    (hh.comp_injective hi)
  have ha (c : ℤ) (he : (N : ℤ)*c + liftTorsion a 0 = 0) : a 0 = 0 := by
    have hh := congrArg (Int.castRingHom (ZMod N)) he
    simpa [liftTorsion] using hh
  have hl (i : Fin 2) : ((liftTorsion a i : ℤ) : ZMod N) = a i := by simp [liftTorsion]
  have hl0 : liftTorsion a 0 = 0 ↔ a 0 = 0 :=
    ⟨fun H ↦ ha 0 (by simpa using H), fun H ↦ by simp [liftTorsion, H]⟩
  change Tendsto (fun z ↦ torsionWeightTwo N (liftTorsion a) z) _ _
  simp_rw [torsionWeightTwo_eq_tsum_rows]
  have hs : (∑' c : ℤ, if c = 0 then torsionPointValue a else 0) = torsionPointValue a := by simp
  rw [← hs]
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro c
    have hlim := (torsionWeightTwoRow_limit (N := N) (N*c+liftTorsion a 0) (liftTorsion a 1)).sub
      (torsionWeightTwoRow_limit (N := N) (N*c) 0)
    by_cases h0 : c = 0
    · subst c
      simpa only [mul_zero, zero_add, hl0, hl, Int.cast_zero, ite_true, torsionPointValue] using hlim
    · have hn : (N : ℤ)*c ≠ 0 := mul_ne_zero (Int.natCast_ne_zero.mpr (NeZero.ne N)) h0
      have hna : (N : ℤ)*c + liftTorsion a 0 ≠ 0 := by
        intro e
        exact hn (by simpa [liftTorsion, ha c e] using e)
      simpa only [h0, hn, hna, ↓reduceIte, sub_zero] using hlim
  · have hheight : ∀ᶠ z : ℍ in atImInfty, (N : ℝ) ≤ z.im :=
      (atImInfty_mem _).mpr ⟨N, fun _ hz ↦ hz⟩
    filter_upwards [hheight] with z hz c
    exact (norm_sub_le ..).trans (add_le_add (hg' _ z hz) (hh' _ z hz))

open TauCeti.EisensteinSeries

/-- The full boundary of a character torsion form is a finite sum at every integral cusp. -/
theorem constantTermAt_charTorsionWeightTwo {u v : ℕ} (ψ : DirichletCharacter ℂ u)
    (φ : DirichletCharacter ℂ v) (huv : u*v ∣ N) (γ : SL(2, ℤ)) :
    constantTermAt γ (charTorsionWeightTwo ψ φ huv) =
      ∑ a : Fin 2 → ZMod N, charWeight N ψ φ
        (a ᵥ* ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N))) * torsionPointValue a := by
  apply tendsto_nhds_unique (tendsto_translate_constantTermAt γ _)
  have slashEq : (weightedTorsionWeightTwo (charWeight N ψ φ) : ℍ → ℂ) ∣[(2 : ℤ)] mapGL ℝ γ =
      _ := (SL_slash (weightedTorsionWeightTwo (charWeight N ψ φ) : ℍ → ℂ) γ).symm.trans
        (weightedTorsionWeightTwo_slash _ γ)
  rw [coe_translate, coe_charTorsionWeightTwo, slashEq]
  change Tendsto (fun z ↦ (weightedTorsionWeightTwo _ : ModularForm _ _) z) _ _
  simp only [weightedTorsionWeightTwo, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact tendsto_finsetSum _ fun a _ ↦ (torsionWeightTwo_limit a).const_mul _

/-- All periods cancel in the boundary of the GP-normalized weight-two form. -/
theorem constantTermAt_normalizedTorsionWeightTwo {u v : ℕ} [NeZero u] [NeZero v]
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (huv : u*v ∣ N) (γ : SL(2, ℤ)) :
    constantTermAt γ (normalizedTorsionWeightTwo ψ φ huv).val =
      (-((v : ℂ)^2) / (4 * gaussSum φ⁻¹ ZMod.stdAddChar)) *
        ∑ a : Fin 2 → ZMod N, charWeight N ψ φ
          (a ᵥ* ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N))) * torsionPointBernoulli a := by
  change constantTermAt γ ((torsionWeightTwoScale φ)⁻¹ • charTorsionWeightTwo ψ φ huv) = _
  rw [map_smul, smul_eq_mul, constantTermAt_charTorsionWeightTwo]
  simp_rw [pointValue_eq, mul_left_comm (charWeight N ψ φ _)]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  by_cases hg : gaussSum φ⁻¹ ZMod.stdAddChar = 0
  · simp [torsionWeightTwoScale, hg]
  · have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
    norm_num [torsionWeightTwoScale]
    field_simp [hg, hv, Real.pi_ne_zero, Complex.I_ne_zero]
    ring

end WeightTwoCusps.Eisenstein
