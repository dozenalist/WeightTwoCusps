module

public import Eisenstein.TorsionWeightOne
import Mathlib.NumberTheory.ModularForms.Identities
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The modular form of weight one attached to a torsion point

The cubic lattice majorant gives quadratic growth on a vertical period
strip. Multiplication by the local parameter gives a periodic holomorphic
function tending to zero at infinity. Its exponential decay bounds the
original function at the cusp.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open _root_.EisensteinSeries UpperHalfPlane Matrix ModularForm Filter Set Asymptotics
open scoped MatrixGroups Topology Manifold

private theorem torsionWeightOneR_bound_strip (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) :
    ∃ d : ℝ, ∀ z ∈ verticalStrip N 1, ‖torsionWeightOneR N a z‖ ≤ d * z.im^2 := by
  let U (x : Fin 2 → ℤ) := r ⟨⟨N,1⟩,one_pos⟩ ^ (-(3 : ℝ)) * ‖x‖ ^ (-(3 : ℝ))
  have hU : Summable U := (summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 3)).mul_left _
  have hi : Function.Injective (fun x : Fin 2 → ℤ ↦ N • x) := by
    intro x y h
    ext i
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N)) (congrFun h i)
  let V (x : Fin 2 → ℤ) := U (N • x + a) + U (N • x)
  have hV : Summable V :=
    (hU.comp_injective ((add_left_injective a).comp hi)).add (hU.comp_injective hi)
  let P := ‖(a 0 : ℂ)‖ * ((N : ℝ)+1) + ‖(a 1 : ℂ)‖
  refine ⟨2 * P^2 * ∑' x, V x, fun z hz ↦ ?_⟩
  have hu (x : Fin 2 → ℤ) : ‖eisSummand 3 x z‖ ≤ U x := by
    simpa only [eisSummand, U, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
      Int.cast_neg, Int.cast_ofNat] using
      summand_bound_of_mem_verticalStrip (k := (3 : ℝ)) (by positivity) x one_pos hz
  have hz' : ‖(z : ℂ)‖ ≤ ((N : ℝ)+1)*z.im := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |z.re| + |z.im| ≤ _
    rw [abs_of_pos z.im_pos]
    have hl := hz.1
    have hh := hz.2
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N) (sub_nonneg.mpr hh)]
  have hL : ‖(a 0 : ℂ)*z+a 1‖ ≤ P*z.im := by
    apply (norm_add_le ..).trans
    rw [norm_mul]
    calc
      _ ≤ ‖(a 0 : ℂ)‖*(((N : ℝ)+1)*z.im) + ‖(a 1 : ℂ)‖*z.im :=
        add_le_add (mul_le_mul_of_nonneg_left hz' (norm_nonneg _)) (le_mul_of_one_le_right (norm_nonneg _) hz.2)
      _ = _ := by unfold P; ring
  have h (x : Fin 2 → ℤ) : ‖torsionWeightOneTerm N a x z‖ ≤ (2*(P*z.im)^2)*V x := by
    apply (torsionWeightOneTerm_bound N a x z).trans
    exact mul_le_mul (by gcongr) (add_le_add (hu _) (hu _)) (by positivity) (by positivity)
  have hs := ((hV.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) h)
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum h (hV.mul_left _)).trans
  rw [tsum_mul_left]
  exact le_of_eq (by ring)

private theorem torsionWeightOne_bound_im (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) :
    ∃ d : ℝ, ∀ z : ℍ, 1 ≤ z.im → ‖torsionWeightOne N a z‖ ≤ d*z.im^2 := by
  obtain ⟨b,hb⟩ := torsionWeightOneR_bound_strip N a
  obtain ⟨c,hc⟩ := torsionWeightOneR_bound_strip N (N • a)
  refine ⟨b + ‖(N:ℂ)⁻¹‖*c, fun z hz ↦ ?_⟩
  obtain ⟨n,hn⟩ := ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N)
  let w := ModularGroup.T ^ ((N:ℤ)*n) • z
  have he : w.im = z.im := by
    dsimp only [w]
    rw [modular_T_zpow_smul z ((N:ℤ)*n)]
    simp
  have hw : w ∈ verticalStrip N 1 := ⟨hn.1, he.symm ▸ hz⟩
  have hp : torsionWeightOne N a w = torsionWeightOne N a z :=
    SlashInvariantForm.T_zpow_width_invariant N 1 n (torsionWeightOneSIF N a) z
  rw [← hp, ← he, torsionWeightOne]
  apply (norm_sub_le ..).trans
  rw [norm_mul, add_mul, mul_assoc]
  exact add_le_add (hb w hw) (mul_le_mul_of_nonneg_left (hc w hw) (norm_nonneg _))

private theorem qParam_periodic {h : ℝ} (hh : 0 < h) : Function.Periodic (Function.Periodic.qParam h) (h : ℂ) := by
  intro w
  simp only [Function.Periodic.qParam, mul_add, add_div, Complex.exp_add,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hh.ne'), Complex.exp_two_pi_mul_I, mul_one]

private theorem bounded_of_quadratic_growth {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hp : Function.Periodic (f ∘ ofComplex) (h : ℂ)) (hf : MDiff f) (d : ℝ)
    (hb : ∀ z : ℍ, 1 ≤ z.im → ‖f z‖ ≤ d*z.im^2) : IsBoundedAtImInfty f := by
  let G (z : ℂ) := Function.Periodic.qParam h z * f (ofComplex z)
  let L := comap Complex.im atTop
  have him : Tendsto Complex.im L atTop := tendsto_comap
  have hgper : Function.Periodic G (h : ℂ) := (qParam_periodic hh).mul hp
  have hgdiff : ∀ᶠ z in L, DifferentiableAt ℂ G z := by
    filter_upwards [him.eventually (eventually_gt_atTop (0:ℝ))] with z hz
    exact (Function.Periodic.differentiable_qParam (h := h) z).mul
      (UpperHalfPlane.mdifferentiableAt_iff.mp (hf ⟨z,hz⟩))
  have hz : ZeroAtFilter L G := by
    rw [ZeroAtFilter, tendsto_zero_iff_norm_tendsto_zero]
    have hdec := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (2*Real.pi/h) (by positivity)
    have hd := ((tendsto_const_nhds (x := d)).mul hdec).comp him
    simp only [mul_zero] at hd
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hd
    filter_upwards [him.eventually (eventually_ge_atTop (1:ℝ))] with z hz
    have hf' := hb ⟨z,lt_of_lt_of_le zero_lt_one hz⟩ hz
    have hw : ofComplex z = ⟨z,lt_of_lt_of_le zero_lt_one hz⟩ := ofComplex_apply_of_im_pos _
    simp only [G, norm_mul, Function.Periodic.norm_qParam, Function.comp_apply, hw]
    calc
      _ ≤ Real.exp (-2 * Real.pi * z.im / h) * (d*z.im^2) :=
        mul_le_mul_of_nonneg_left hf' (Real.exp_pos _).le
      _ = _ := by simp only [Real.rpow_two]; rw [show -2*Real.pi*z.im/h = -(2*Real.pi/h)*z.im by ring]; ring
  have hdec := Function.Periodic.exp_decay_of_zero_at_inf hh hgper hgdiff hz
  obtain ⟨C,hC⟩ := hdec.bound
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨C, ?_⟩
  filter_upwards [tendsto_coe_atImInfty.eventually hC] with z hz'
  simp only [G, norm_mul, Function.Periodic.norm_qParam, ofComplex_apply, UpperHalfPlane.coe_im,
    Real.norm_of_nonneg (Real.exp_pos _).le] at hz'
  simp only [Pi.one_apply, norm_one, mul_one]
  have hr := Real.exp_pos (-2 * Real.pi * z.im / h)
  exact (le_of_mul_le_mul_left (by simpa only [mul_comm C] using hz') hr)

/-- All integral translates are bounded at infinity by the weight-one slash law. -/
theorem isBoundedAtImInfty_torsionWeightOne (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) :
    IsBoundedAtImInfty (torsionWeightOne N a) := by
  obtain ⟨d,hd⟩ := torsionWeightOne_bound_im N a
  apply bounded_of_quadratic_growth (Nat.cast_pos.mpr (NeZero.pos N))
    (SlashInvariantFormClass.periodic_comp_ofComplex (torsionWeightOneSIF N a) (by simp))
    (torsionWeightOne_mdifferentiable a) d hd

/-- The weight-one modular form of a torsion point on the principal congruence subgroup. -/
def torsionWeightOneMF (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) :
    ModularForm (CongruenceSubgroup.Gamma N) 1 where
  toSlashInvariantForm := torsionWeightOneSIF N a
  holo' := torsionWeightOne_mdifferentiable a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    change IsBoundedAtImInfty (torsionWeightOne N a ∣[(1 : ℤ)] γ)
    rw [torsionWeightOne_slash]
    exact isBoundedAtImInfty_torsionWeightOne N _

end WeightTwoCusps.Eisenstein
