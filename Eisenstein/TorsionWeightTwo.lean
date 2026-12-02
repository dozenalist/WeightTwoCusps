module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Weighted
public import Mathlib.Analysis.Complex.Periodic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regularized weight-two lattice sums at torsion points

Subtracting the unshifted summand before summation makes the difference
absolutely summable on the two-dimensional lattice. Its sum is independent
of the chosen lift of the torsion point and transforms with weight two.
The horizontal rows have the weight-two Lipschitz expansion. Its geometric
decay gives cusp boundedness, yielding the principal-level modular form
`torsionWeightTwoMF`.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open _root_.EisensteinSeries UpperHalfPlane Matrix ModularForm
open scoped MatrixGroups Topology Manifold
open Filter Set

private theorem norm_inv_sq_sub (u v : ℂ) :
    ‖u⁻¹ ^ 2 - v⁻¹ ^ 2‖ ≤ 2 * ‖u - v‖ * (‖u⁻¹‖ ^ 3 + ‖v⁻¹‖ ^ 3) := by
  rcases eq_or_ne u 0 with rfl | hu
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    simp [norm_inv, norm_pow]
    field_simp
    nlinarith [norm_pos_iff.mpr hv]
  rcases eq_or_ne v 0 with rfl | hv
  · simp [norm_inv, norm_pow]
    field_simp
    nlinarith [norm_pos_iff.mpr hu]
  have h : u⁻¹ ^ 2 - v⁻¹ ^ 2 = (v-u) * (u⁻¹ ^ 2 * v⁻¹ + u⁻¹ * v⁻¹ ^ 2) := by
    field_simp
    ring
  rw [h, norm_mul, norm_sub_rev, mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ‖u⁻¹ ^ 2 * v⁻¹‖ + ‖u⁻¹ * v⁻¹ ^ 2‖ := norm_add_le _ _
    _ ≤ _ := by
      simp only [norm_mul, norm_pow]
      rcases le_total ‖u⁻¹‖ ‖v⁻¹‖ with hle | hle
      · have h' : ‖u⁻¹‖^2 * ‖v⁻¹‖ + ‖u⁻¹‖ * ‖v⁻¹‖^2 ≤
            ‖v⁻¹‖^2 * ‖v⁻¹‖ + ‖v⁻¹‖ * ‖v⁻¹‖^2 := by gcongr
        nlinarith [pow_nonneg (norm_nonneg u⁻¹) 3]
      · have h' : ‖u⁻¹‖^2 * ‖v⁻¹‖ + ‖u⁻¹‖ * ‖v⁻¹‖^2 ≤
            ‖u⁻¹‖^2 * ‖u⁻¹‖ + ‖u⁻¹‖ * ‖u⁻¹‖^2 := by gcongr
        nlinarith [pow_nonneg (norm_nonneg v⁻¹) 3]

private theorem eisSummand_two_sub_bound (a x : Fin 2 → ℤ) (z : ℍ) :
    ‖eisSummand 2 (x+a) z - eisSummand 2 x z‖ ≤
      2 * ‖(a 0 : ℂ) * z + a 1‖ * (‖eisSummand 3 (x+a) z‖ + ‖eisSummand 3 x z‖) := by
  let u : ℂ := ((x+a) 0 : ℂ) * z + (x+a) 1
  let v : ℂ := (x 0 : ℂ) * z + x 1
  have hd : u-v = (a 0 : ℂ) * z + a 1 := by simp [u, v, add_mul]; ring
  have hu := norm_inv_sq_sub u v
  rw [hd] at hu
  simpa only [eisSummand, Function.comp_apply, Pi.add_apply, u, v,
    _root_.zpow_neg, zpow_ofNat, ← inv_pow, norm_pow] using hu

/-- A torsion difference at weight two is dominated by two absolutely
convergent weight-three lattice majorants. -/
theorem summable_weightTwo_difference (a : Fin 2 → ℤ) (z : ℍ) :
    Summable (fun x : Fin 2 → ℤ ↦ eisSummand 2 (x+a) z - eisSummand 2 x z) := by
  have h := summable_norm_eisSummand (k := 3) (by decide) z
  have hs := ((h.comp_injective (add_left_injective a)).add h).mul_left
    (2 * ‖(a 0 : ℂ) * z + a 1‖)
  exact hs.of_norm_bounded fun x ↦ eisSummand_two_sub_bound a x z

/-- The regularized sum on a torsion coset. The integer pair a denotes a
point of (ℤ/Nℤ)². -/
def torsionWeightTwo (N : ℕ) (a : Fin 2 → ℤ) (z : ℍ) : ℂ :=
  ∑' x : Fin 2 → ℤ, (eisSummand 2 (N • x + a) z - eisSummand 2 (N • x) z)

private theorem lattice_smul_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun x : Fin 2 → ℤ ↦ N • x) := by
  intro x y h
  ext i
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N)) (congrFun h i)

theorem summable_torsionWeightTwo {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) (z : ℍ) :
    Summable (fun x : Fin 2 → ℤ ↦ eisSummand 2 (N • x+a) z - eisSummand 2 (N • x) z) :=
  (summable_weightTwo_difference a z).comp_injective (lattice_smul_injective N)

private theorem eisSummand_two_neg (x : Fin 2 → ℤ) (z : ℍ) :
    eisSummand 2 (-x) z = eisSummand 2 x z := by
  simp only [eisSummand, Pi.neg_apply, Int.cast_neg, neg_mul, ← neg_add, _root_.zpow_neg, zpow_ofNat,
    even_two.neg_pow]

private theorem torsionWeightTwo_period_zero (N : ℕ) (b : Fin 2 → ℤ) (z : ℍ) :
    torsionWeightTwo N (N • b) z = 0 := by
  let F (x : Fin 2 → ℤ) := eisSummand 2 (N • x + N • b) z - eisSummand 2 (N • x) z
  have he (x : Fin 2 → ℤ) : F (-x + -b) = -F x := by
    unfold F
    rw [show N • (-x + -b) = -(N • x + N • b) by simp only [smul_add, smul_neg, neg_add],
      show -(N • x + N • b) + N • b = -(N • x) by abel,
      eisSummand_two_neg, eisSummand_two_neg, neg_sub]
  have h := ((Equiv.neg (Fin 2 → ℤ)).trans (Equiv.addRight (-b))).tsum_eq F
  change (∑' x, F (-x + -b)) = ∑' x, F x at h
  simp_rw [he, tsum_neg] at h
  exact CharZero.neg_eq_self_iff.mp h

/-- Periodicity in the torsion index uses absolute summability only after
subtraction. The change of unshifted origins vanishes under x ↦ −x−b. -/
theorem torsionWeightTwo_add_period {N : ℕ} [NeZero N] (a b : Fin 2 → ℤ) :
    torsionWeightTwo N (a + N • b) = torsionWeightTwo N a := by
  funext z
  let F (x : Fin 2 → ℤ) := eisSummand 2 (N • x+a) z - eisSummand 2 (N • x) z
  have hs : Summable (fun x ↦ F (x+b)) :=
    (summable_torsionWeightTwo a z).comp_injective (add_left_injective b)
  have h (x : Fin 2 → ℤ) : eisSummand 2 (N • x + (a + N • b)) z - eisSummand 2 (N • x) z =
      F (x+b) + (eisSummand 2 (N • x+N • b) z - eisSummand 2 (N • x) z) := by
    simp only [F, smul_add, show N • x + N • b + a = N • x + (a + N • b) by abel]
    abel
  have hF : (∑' x, F (x+b)) = ∑' x, F x := (Equiv.addRight b).tsum_eq F
  rw [torsionWeightTwo, tsum_congr h, hs.tsum_add (summable_torsionWeightTwo _ z),
    hF]
  change torsionWeightTwo N a z + torsionWeightTwo N (N • b) z = _
  rw [torsionWeightTwo_period_zero, add_zero]

/-- Weight-two covariance on the entire modular group, before any choice
of congruence representatives. -/
theorem torsionWeightTwo_slash (N : ℕ) (a : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    torsionWeightTwo N a ∣[(2 : ℤ)] γ = torsionWeightTwo N (a ᵥ* γ) := by
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := Matrix.toLinearEquivRight'OfInv
    (M := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) (M' := (γ : Matrix (Fin 2) (Fin 2) ℤ))
    (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  funext z
  rw [SL_slash_apply, _root_.zpow_neg, mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ (denom_ne_zero γ z))]
  simp_rw [torsionWeightTwo, eisSummand_SL2_apply, ← mul_sub, tsum_mul_left,
    add_vecMul, smul_vecMul]
  rw [mul_comm]
  apply congrArg (fun t : ℂ ↦ t * (denom γ z)^ (2 : ℤ))
  let F (x : Fin 2 → ℤ) := eisSummand 2 (N • x + a ᵥ* γ) z - eisSummand 2 (N • x) z
  have h : (∑' x, F (e x)) = ∑' x, F x := e.tsum_eq F
  have he (x : Fin 2 → ℤ) : e x = x ᵥ* γ := rfl
  simpa only [F, he] using h

theorem torsionWeightTwo_congr {N : ℕ} [NeZero N] {a b : Fin 2 → ℤ}
    (h : ∀ i, (a i : ZMod N) = (b i : ZMod N)) :
    torsionWeightTwo N a = torsionWeightTwo N b := by
  have hd (i : Fin 2) : (N : ℤ) ∣ a i - b i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [h])
  choose c hc using hd
  have he : a = b + N • c := by
    ext i
    change a i = b i + ↑N * c i
    rw [← hc i]
    abel
  rw [he, torsionWeightTwo_add_period]

/-- A regularized torsion row is slash invariant on the principal
congruence subgroup. -/
def torsionWeightTwoSIF (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) :
    SlashInvariantForm (CongruenceSubgroup.Gamma N) 2 where
  toFun := torsionWeightTwo N a
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    change torsionWeightTwo N a ∣[(2 : ℤ)]
      (SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) = _
    rw [← SL_slash, torsionWeightTwo_slash]
    apply torsionWeightTwo_congr
    intro i
    have h := congrFun (TauCeti.EisensteinSeries.intCast_comp_vecMul (N := N) a γ) i
    simpa [CongruenceSubgroup.Gamma_mem'.mp hγ] using h

/-- The regularized lattice sum converges uniformly on each compact subset of ℍ. -/
theorem torsionWeightTwo_tendstoLocallyUniformly {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) :
    TendstoLocallyUniformly (fun s : Finset (Fin 2 → ℤ) ↦ fun z : ℍ ↦
      ∑ x ∈ s, (eisSummand 2 (N • x+a) z - eisSummand 2 (N • x) z))
      (torsionWeightTwo N a) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, hstrip⟩ := subset_verticalStrip_of_isCompact hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fun z : ℍ ↦ (a 0 : ℂ)*z + a 1) (by fun_prop)
  let U (x : Fin 2 → ℤ) := r ⟨⟨A,B⟩,hB⟩ ^ (-(3 : ℝ)) * ‖x‖ ^ (-(3 : ℝ))
  have hU : Summable U := (summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 3)).mul_left _
  have hu (x : Fin 2 → ℤ) (z : ℍ) (hz : z ∈ K) : ‖eisSummand 3 x z‖ ≤ U x := by
    simpa only [eisSummand, U, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
      Int.cast_neg, Int.cast_ofNat] using
      summand_bound_of_mem_verticalStrip (k := (3 : ℝ)) (by positivity) x hB (hstrip hz)
  have hi := lattice_smul_injective N
  have hsum := ((hU.comp_injective ((add_left_injective a).comp hi)).add
    (hU.comp_injective hi)).mul_left (2*C)
  refine tendstoUniformlyOn_tsum (hu := hsum) (fun x z hz ↦ ?_)
  apply (eisSummand_two_sub_bound a (N • x) z).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hC z hz) (by norm_num))
    (add_le_add (hu _ z hz) (hu _ z hz)) (by positivity)
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans (hC z hz)))

/-- Each regularized torsion lattice sum is holomorphic on the upper half-plane. -/
theorem torsionWeightTwo_mdifferentiable {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) :
    MDiff (torsionWeightTwoSIF N a) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕ(torsionWeightTwoSIF N a)) τ.1 by
    convert! MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (torsionWeightTwoSIF N a) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  have hloc : TendstoLocallyUniformlyOn (fun s : Finset (Fin 2 → ℤ) ↦
      ↑ₕ(fun z : ℍ ↦ ∑ x ∈ s, (eisSummand 2 (N • x+a) z - eisSummand 2 (N • x) z)))
      (↑ₕ(torsionWeightTwoSIF N a)) atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact torsionWeightTwo_tendstoLocallyUniformly a
    · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
        mapsTo_range_iff, Set.mem_univ, forall_const]
  exact hloc.differentiableOn (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun x _ ↦ (eisSummand_extension_differentiableOn 2 _).sub
      (eisSummand_extension_differentiableOn 2 _)) isOpen_upperHalfPlaneSet

/-- A single horizontal row of the torsion lattice. -/
def torsionWeightTwoRow (N : ℕ) (c b : ℤ) (z : ℍ) : ℂ :=
  ∑' d : ℤ, eisSummand 2 ![c, (N : ℤ)*d+b] z

theorem summable_torsionWeightTwoRow (N : ℕ) [NeZero N] (c b : ℤ) (z : ℍ) :
    Summable (fun d : ℤ ↦ eisSummand 2 ![c, (N : ℤ)*d+b] z) := by
  have hi : Function.Injective (fun d : ℤ ↦ (N : ℤ)*d+b) := fun _ _ h ↦
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N)) (add_right_cancel h)
  simpa [Function.comp_def, eisSummand, _root_.zpow_neg] using
    (linear_right_summable (z : ℂ) c (k := 2) (by decide)).comp_injective hi

private theorem tsum_torsionWeightTwoRow_sub (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) (z : ℍ) (c : ℤ) :
    (∑' d : ℤ, (eisSummand 2 (N • ![c,d]+a) z - eisSummand 2 (N • ![c,d]) z)) =
      torsionWeightTwoRow N (N*c+a 0) (a 1) z - torsionWeightTwoRow N (N*c) 0 z := by
  rw [torsionWeightTwoRow, torsionWeightTwoRow,
    ← (summable_torsionWeightTwoRow N (N*c+a 0) (a 1) z).tsum_sub
      (summable_torsionWeightTwoRow N (N*c) 0 z)]
  exact tsum_congr fun d ↦ by simp [eisSummand]

/-- Fubini gives an unconditionally summable series of horizontal row differences. -/
theorem summable_torsionWeightTwo_rows (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) (z : ℍ) :
    Summable (fun c : ℤ ↦ torsionWeightTwoRow N (N*c+a 0) (a 1) z - torsionWeightTwoRow N (N*c) 0 z) := by
  have h := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_torsionWeightTwo (N := N) a z)
  exact h.prod.congr (tsum_torsionWeightTwoRow_sub N a z)

/-- Fubini applies to the differences before splitting the two horizontal rows. -/
theorem torsionWeightTwo_eq_tsum_rows (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) (z : ℍ) :
    torsionWeightTwo N a z = ∑' c : ℤ,
      (torsionWeightTwoRow N (N*c+a 0) (a 1) z - torsionWeightTwoRow N (N*c) 0 z) := by
  let F (x : Fin 2 → ℤ) := eisSummand 2 (N • x+a) z - eisSummand 2 (N • x) z
  have h := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_torsionWeightTwo (N := N) a z)
  change (∑' x, F x) = _
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq F]
  rw [show (∑' p, F ((finTwoArrowEquiv ℤ).symm p)) =
      ∑' c : ℤ, ∑' d : ℤ, F ((finTwoArrowEquiv ℤ).symm (c,d)) from h.tsum_prod]
  exact tsum_congr (tsum_torsionWeightTwoRow_sub N a z)

/-- The positive horizontal rows have the Lipschitz Fourier expansion in
closed form, using the sum of n qⁿ. -/
theorem torsionWeightTwoRow_pos (N : ℕ) [NeZero N] {c : ℤ} (hc : 0 < c) (b : ℤ) (z : ℍ) :
    let q := Function.Periodic.qParam N ((c : ℂ)*z+b)
    torsionWeightTwoRow N c b z = (N : ℂ)⁻¹^2 * (-2 * Real.pi * Complex.I)^2 *
      (q / (1-q)^2) := by
  let w : ℍ := ⟨((c : ℂ)*z+b)/N, by simpa using
    (div_pos (mul_pos (Int.cast_pos.mpr hc) z.2) (Nat.cast_pos.mpr (NeZero.pos N)) : (0:ℝ) < _)⟩
  let q := Function.Periodic.qParam N ((c : ℂ)*z+b)
  have hq : Complex.exp (2 * Real.pi * Complex.I * w) = q := by
    dsimp [q, w, Function.Periodic.qParam]
    ring_nf
  have h (d : ℤ) : eisSummand 2 ![c,(N:ℤ)*d+b] z =
      (N : ℂ)⁻¹^2 * (1 / ((w:ℂ)+d)^2) := by
    have he : (c : ℂ)*z+((N : ℤ)*d+b : ℤ) = N*((w : ℂ)+d) := by
      dsimp [w]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
      ring
    simp only [eisSummand, Matrix.cons_val_zero, Matrix.cons_val_one, he,
      _root_.zpow_neg, zpow_ofNat, mul_pow, mul_inv, one_div, inv_pow]
  simp only [torsionWeightTwoRow, h, tsum_mul_left]
  have H := _root_.EisensteinSeries.qExpansion_identity (k := 1) (by decide) w
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    tsum_coe_mul_geometric_of_norm_lt_one (norm_exp_two_pi_I_lt_one w)] at H
  rw [H, hq]
  exact (mul_assoc ..).symm

theorem torsionWeightTwoRow_neg (N : ℕ) (c b : ℤ) (z : ℍ) :
    torsionWeightTwoRow N (-c) (-b) z = torsionWeightTwoRow N c b z := by
  rw [torsionWeightTwoRow, torsionWeightTwoRow, ← tsum_comp_neg]
  refine tsum_congr fun d ↦ ?_
  simp only [mul_neg, ← neg_add]
  exact eisSummand_two_neg ![c,(N : ℤ)*d+b] z

private def rowRate := Real.exp (-2 * Real.pi)

private theorem rowRate_lt_one : rowRate < 1 :=
  Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])

private theorem rowRate_pos : 0 < rowRate := Real.exp_pos _

private def rowScale (N : ℕ) : ℝ :=
  ‖(N : ℂ)⁻¹^2 * (-2 * Real.pi * Complex.I)^2‖ / (1-rowRate)^2

private theorem torsionWeightTwoRow_pos_bound (N : ℕ) [NeZero N] {c : ℤ} (hc : 0 < c)
    (b : ℤ) (z : ℍ) (hz : (N : ℝ) ≤ z.im) :
    ‖torsionWeightTwoRow N c b z‖ ≤ rowScale N * rowRate ^ c.natAbs := by
  let q := Function.Periodic.qParam N ((c : ℂ)*z+b)
  have hq : ‖q‖ ≤ rowRate ^ c.natAbs := by
    rw [show ‖q‖ = Real.exp (-2 * Real.pi * ((c : ℂ)*z+b).im / N) from
      Function.Periodic.norm_qParam .., rowRate, ← Real.exp_nat_mul, Real.exp_le_exp]
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
      zero_mul, Nat.cast_natAbs, abs_of_pos hc]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))]
    change -2 * Real.pi * ((c:ℝ) * z.im) ≤ (c:ℝ) * (-2 * Real.pi) * N
    rw [show -2 * Real.pi * ((c:ℝ) * z.im) = (c:ℝ) * (-2 * Real.pi) * z.im by ring]
    exact mul_le_mul_of_nonpos_left hz (mul_nonpos_of_nonneg_of_nonpos (Int.cast_pos.mpr hc).le
      (by nlinarith [Real.pi_pos]))
  have hc' : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc.ne'
  have hq' : ‖q‖ ≤ rowRate :=
    hq.trans (pow_le_of_le_one (Real.exp_pos _).le rowRate_lt_one.le hc')
  have hd : 1-rowRate ≤ ‖1-q‖ := by
    calc 1-rowRate ≤ 1-‖q‖ := by linarith
         _ ≤ ‖1-q‖ := by simpa using norm_sub_norm_le (1 : ℂ) q
  have hpos := sub_pos.mpr rowRate_lt_one
  have hd' : (1-rowRate)^2 ≤ ‖1-q‖^2 := by gcongr
  rw [torsionWeightTwoRow_pos N hc]
  change ‖_ * (q / (1-q)^2)‖ ≤ _
  rw [norm_mul, norm_div, norm_pow]
  calc
    _ ≤ ‖(N : ℂ)⁻¹^2 * (-2 * Real.pi * Complex.I)^2‖ * (rowRate^c.natAbs / (1-rowRate)^2) := by
      gcongr
      · exact pow_nonneg rowRate_pos.le _
    _ = _ := by unfold rowScale; ring

private theorem torsionWeightTwoRow_bound (N : ℕ) [NeZero N] (b : ℤ) :
    ∃ C : ℝ, ∀ c : ℤ, ∀ z : ℍ, (N : ℝ) ≤ z.im →
      ‖torsionWeightTwoRow N c b z‖ ≤ C * rowRate ^ c.natAbs := by
  refine ⟨max (rowScale N) ‖torsionWeightTwoRow N 0 b UpperHalfPlane.I‖, fun c z hz ↦ ?_⟩
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [← torsionWeightTwoRow_neg]
    exact (torsionWeightTwoRow_pos_bound N (neg_pos.mpr hc) (-b) z hz).trans
      (by rw [Int.natAbs_neg]; exact mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg rowRate_pos.le _))
  · simp [torsionWeightTwoRow, eisSummand]
  · exact (torsionWeightTwoRow_pos_bound N hc b z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg rowRate_pos.le _))

/-- The horizontal-row formula supplies a summable geometric bound all the way to the cusp. -/
theorem isBoundedAtImInfty_torsionWeightTwo (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) :
    IsBoundedAtImInfty (torsionWeightTwo N a) := by
  have hs : Summable fun c : ℤ ↦ rowRate^c.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hr := summable_geometric_of_lt_one rowRate_pos.le rowRate_lt_one
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using And.intro hr hr
  obtain ⟨C,hC⟩ := torsionWeightTwoRow_bound N (a 1)
  obtain ⟨D,hD⟩ := torsionWeightTwoRow_bound N 0
  have hi : Function.Injective (fun c : ℤ ↦ (N:ℤ)*c) :=
    mul_right_injective₀ (Int.natCast_ne_zero.mpr (NeZero.ne N))
  have hS := ((hs.mul_left C).comp_injective ((add_left_injective (a 0)).comp hi)).add
    ((hs.mul_left D).comp_injective hi)
  rw [isBoundedAtImInfty_iff]
  refine ⟨∑' c : ℤ, (C*rowRate^((N:ℤ)*c+a 0).natAbs + D*rowRate^((N:ℤ)*c).natAbs),
    N, fun z hz ↦ ?_⟩
  rw [torsionWeightTwo_eq_tsum_rows]
  have h (c : ℤ) : ‖torsionWeightTwoRow N (N*c+a 0) (a 1) z - torsionWeightTwoRow N (N*c) 0 z‖ ≤
      C*rowRate^((N:ℤ)*c+a 0).natAbs + D*rowRate^((N:ℤ)*c).natAbs :=
    (norm_sub_le ..).trans (add_le_add (hC _ _ hz) (hD _ _ hz))
  exact (norm_tsum_le_tsum_norm (hS.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h)).trans
    ((hS.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h).tsum_le_tsum h hS)

/-- The regularized weight-two series of an arbitrary torsion point, as a modular form. -/
def torsionWeightTwoMF (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) :
    ModularForm (CongruenceSubgroup.Gamma N) 2 where
  toSlashInvariantForm := torsionWeightTwoSIF N a
  holo' := torsionWeightTwo_mdifferentiable a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    change IsBoundedAtImInfty (torsionWeightTwo N a ∣[(2 : ℤ)] γ)
    rw [torsionWeightTwo_slash]
    exact isBoundedAtImInfty_torsionWeightTwo N _

/-- A single summable majorant bounds every horizontal row above height N. -/
theorem torsionWeightTwoRow_majorant (N : ℕ) [NeZero N] (b : ℤ) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ c (z : ℍ), (N : ℝ) ≤ z.im →
      ‖torsionWeightTwoRow N c b z‖ ≤ g c := by
  obtain ⟨C, hC⟩ := torsionWeightTwoRow_bound N b
  refine ⟨fun c ↦ C * rowRate ^ c.natAbs, Summable.mul_left _ ?_, hC⟩
  rw [summable_int_iff_summable_nat_and_neg]
  have h := summable_geometric_of_lt_one rowRate_pos.le rowRate_lt_one
  simpa only [Int.natAbs_neg, Int.natAbs_natCast] using And.intro h h

end WeightTwoCusps.Eisenstein
