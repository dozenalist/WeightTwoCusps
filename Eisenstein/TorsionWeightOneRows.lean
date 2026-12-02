module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
public import Eisenstein.TorsionWeightOne

/-! # Horizontal rows of the weight-one torsion Eisenstein series

The two-sided cotangent sums use symmetric intervals. Their linear
combination agrees with the ordinary sum of each regularized horizontal row.
-/

@[expose] public noncomputable section

open Complex UpperHalfPlane Filter Finset SummationFilter
open scoped Real Topology

namespace WeightTwoCusps.Eisenstein

/-- Coefficients in powers of `exp(2πiz/N)` for the lift with `0 ≤ a,b < N`. -/
def torsionWeightOneFourierCoeff (N : ℕ) [NeZero N] (a b : ZMod N) (n : ℕ) : ℂ :=
  if n = 0 then
    if a = 0 then π * Complex.cot (π * (b.val : ℂ) / N) / N
    else (2 * π * Complex.I / N) * ((a.val : ℂ) / N - 1 / 2)
  else (-2 * π * Complex.I / N) * ∑ d ∈ n.divisors,
    ((if ((n / d : ℕ) : ZMod N) = a then ZMod.stdAddChar (b * (d : ZMod N)) else 0) -
      (if ((n / d : ℕ) : ZMod N) = -a then ZMod.stdAddChar (-(b * (d : ZMod N))) else 0))

private theorem paired_partial (g : ℤ → ℂ) (n : ℕ) :
    ∑ d ∈ Icc (-(n : ℤ)) n, g d =
      g 0 + ∑ j ∈ range n, (g (-(j + 1 : ℤ)) + g (j + 1 : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, sum_Icc_succ_eq_add_endpoints, ih, sum_range_succ]
    ring

private theorem symmetric_inv_off_poles {x : ℂ} (hx : x ∈ Complex.integerComplement) :
    HasSum (fun d : ℤ ↦ (x + d)⁻¹) (π * Complex.cot (π * x)) (symmetricIco ℤ) := by
  apply HasSum.hasSum_symmetricIco_of_hasSum_symmetricIcc
  · rw [hasSum_symmetricIcc_iff]
    simp_rw [paired_partial]
    have h := ((summable_cotTerm hx).hasSum.tendsto_sum_nat).const_add x⁻¹
    rw [← cot_series_rep' hx] at h
    simpa [cotTerm, sub_eq_add_neg, one_div, add_left_comm, add_comm, add_assoc] using h
  · simpa [one_div] using (EisensteinSeries.tendsto_zero_inv_linear x 1).neg

/-- Translating a horizontal profile through `a` rows contributes the jump
between its two limiting values, once per row. -/
theorem symmetric_shift_sub (g : ℤ → ℂ) (neg pos : ℂ)
    (hm : Tendsto g atBot (𝓝 neg)) (hp : Tendsto g atTop (𝓝 pos)) (a : ℕ) :
    HasSum (fun c : ℤ ↦ g (c + a) - g c) ((a : ℂ) * (pos-neg)) (symmetricIco ℤ) := by
  have step (j : ℤ) : HasSum (fun c : ℤ ↦ g (c + j + 1) - g (c + j))
      (pos-neg) (symmetricIco ℤ) := by
    rw [hasSum_symmetricIco_int_iff]
    have endpoint (n : ℕ) : ∑ c ∈ Ico (-(n : ℤ)) n, (g (c+j+1) - g (c+j)) =
        g (n+j) - g (-n+j) := by
      have h := sum_Ico_int_sub n (fun c ↦ -g (c+j))
      simpa only [neg_sub_neg, add_right_comm _ 1 j] using h
    simp_rw [endpoint]
    exact (hp.comp (tendsto_atTop_add_const_right _ j tendsto_natCast_atTop_atTop)).sub
      (hm.comp (tendsto_atBot_add_const_right _ j
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)))
  induction a with
  | zero => simp
  | succ a ih =>
    convert (step a).add ih using 1
    · ext c
      simp [add_assoc]
    · push_cast
      ring

private theorem inv_upper (x : ℂ) :
    Tendsto (fun c : ℤ ↦ (x + c)⁻¹) atTop (𝓝 0) := by
  rw [← Nat.map_cast_int_atTop, tendsto_map'_iff]
  simpa [one_div, Function.comp_def] using EisensteinSeries.tendsto_zero_inv_linear x 1

private theorem inv_lower (x : ℂ) :
    Tendsto (fun c : ℤ ↦ (x + c)⁻¹) atBot (𝓝 0) := by
  simpa [Function.comp_def, ← neg_add, neg_inv, add_comm] using
    ((inv_upper (-x)).neg.comp tendsto_neg_atBot_atTop)

private theorem symmetric_inv_zero :
    HasSum (fun d : ℤ ↦ (d : ℂ)⁻¹) 0 (symmetricIco ℤ) := by
  apply HasSum.hasSum_symmetricIco_of_hasSum_symmetricIcc
  · rw [hasSum_symmetricIcc_iff]
    simp_rw [paired_partial]
    simp only [Int.cast_neg, inv_neg, neg_add_cancel, Finset.sum_const_zero, Int.cast_zero,
      inv_zero, zero_add]
    exact tendsto_const_nhds
  · simpa [one_div] using (EisensteinSeries.tendsto_zero_inv_linear 0 0).neg

/-- The symmetric sum uses the total inverse at poles. In particular it is
zero when the row parameter is an integer. -/
theorem hasSum_symmetric_inv_cot (x : ℂ) :
    HasSum (fun d : ℤ ↦ (x + d)⁻¹) (π * Complex.cot (π * x)) (symmetricIco ℤ) := by
  by_cases hx : x ∈ Complex.integerComplement
  · exact symmetric_inv_off_poles hx
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, (j : ℂ) = x := by simpa [Complex.integerComplement] using hx
  have cot_zero : π * Complex.cot (π * (j : ℂ)) = 0 := by
    simp [Complex.cot, mul_comm (π : ℂ) _, Complex.sin_int_mul_pi]
  rw [cot_zero]
  cases j with
  | ofNat a =>
    have h := symmetric_shift_sub (fun c : ℤ ↦ (c : ℂ)⁻¹) 0 0
      (by simpa using inv_lower 0) (by simpa using inv_upper 0) a
    simpa [add_comm] using h.add symmetric_inv_zero
  | negSucc a =>
    let x : ℂ := Int.negSucc a
    have h := symmetric_shift_sub (fun c : ℤ ↦ (x+c)⁻¹) 0 0
      (inv_lower x) (inv_upper x) (a+1)
    convert symmetric_inv_zero.sub h using 1
    · ext c
      have hx : x + ((c + (a+1 : ℕ) : ℤ) : ℂ) = c := by simp [x]; ring
      rw [hx]
      ring
    · simp

/-- The ordinary sum of any absolutely summable difference of two simple
pole rows is the difference of their cotangents. -/
theorem tsum_inv_row_sub (x y : ℂ) (hs : Summable fun d : ℤ ↦ (x+d)⁻¹ - (y+d)⁻¹) :
    ∑' d : ℤ, ((x+d)⁻¹ - (y+d)⁻¹) = π * Complex.cot (π*x) - π * Complex.cot (π*y) :=
  tendsto_nhds_unique (hs.hasSum.mono_left (symmetricIco ℤ).le_atTop)
    ((hasSum_symmetric_inv_cot x).sub (hasSum_symmetric_inv_cot y))

/-- Cotangent profile of an ordered horizontal row. -/
def cotRow (w : ℂ) : ℂ := π * Complex.cot (π * w)

private theorem regularized_scaling {D : ℂ} (hD : D ≠ 0) (w t : ℂ) :
    (D*w+t)⁻¹ - (D*w)⁻¹ + t*((D*w)⁻¹)^2 -
      D⁻¹*((D*w+D*t)⁻¹ - (D*w)⁻¹ + D*t*((D*w)⁻¹)^2) =
    D⁻¹*((w+t/D)⁻¹ - w⁻¹) - D⁻¹*D⁻¹*((w+t)⁻¹-w⁻¹) := by
  have h₁ : (D*w+t)⁻¹ = D⁻¹*(w+t/D)⁻¹ := by rw [← mul_inv]; congr 1; field_simp
  have h₂ : (D*w+D*t)⁻¹ = D⁻¹*(w+t)⁻¹ := by rw [← mul_inv, mul_add]
  have hc : D⁻¹*(D*t*((D*w)⁻¹)^2) = t*((D*w)⁻¹)^2 := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
  rw [mul_add D⁻¹ _ _, hc, h₁, h₂, mul_inv D w]
  ring

private theorem corrected_term {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) (z : ℍ) (c d : ℤ) :
    torsionWeightOneTerm N a ![c,d] z - (N : ℂ)⁻¹ * torsionWeightOneTerm N (N • a) ![c,d] z =
      (N : ℂ)⁻¹ * ((((c : ℂ)*z + ((a 0 : ℂ)*z+a 1)/N) + d)⁻¹ - ((c : ℂ)*z+d)⁻¹) -
        (N : ℂ)⁻¹*(N : ℂ)⁻¹ * ((((c : ℂ)*z + ((a 0 : ℂ)*z+a 1)) + d)⁻¹ - ((c : ℂ)*z+d)⁻¹) := by
  have he := regularized_scaling (D := (N : ℂ)) (Nat.cast_ne_zero.mpr (NeZero.ne N))
    ((c : ℂ)*z+d) ((a 0 : ℂ)*z+a 1)
  convert he using 1
  · simp only [torsionWeightOneTerm, EisensteinSeries.eisSummand, _root_.zpow_neg,
      Pi.smul_apply, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg, zpow_ofNat,
      pow_one, ← inv_pow]
    ring_nf
  · ring_nf

/-- The absolute convergence of the double regularization makes its outer row
sum unconditional, even though each individual cotangent expansion is symmetric. -/
theorem hasSum_torsionWeightOne_cotRows {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) (z : ℍ) :
    HasSum (fun c : ℤ ↦ (N : ℂ)⁻¹ *
      (cotRow ((c : ℂ)*z + ((a 0 : ℂ)*z+a 1)/N) - cotRow ((c : ℂ)*z)) -
        (N : ℂ)⁻¹*(N : ℂ)⁻¹ * (cotRow ((c : ℂ)*z + ((a 0 : ℂ)*z+a 1)) - cotRow ((c : ℂ)*z)))
      (torsionWeightOne N a z) := by
  let F (p : ℤ × ℤ) := torsionWeightOneTerm N a ![p.1,p.2] z -
    (N : ℂ)⁻¹ * torsionWeightOneTerm N (N • a) ![p.1,p.2] z
  have absolute (t : Fin 2 → ℤ) : Summable (fun p : ℤ × ℤ ↦ torsionWeightOneTerm N t ![p.1,p.2] z) :=
    (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_torsionWeightOneTerm t z)
  have hF : Summable F := (absolute a).sub ((absolute (N • a)).mul_left _)
  have total : ∑' p, F p = torsionWeightOne N a z := by
    rw [torsionWeightOne, torsionWeightOneR, torsionWeightOneR, ← tsum_mul_left, ← (summable_torsionWeightOneTerm a z).tsum_sub
      ((summable_torsionWeightOneTerm (N • a) z).mul_left _)]
    exact (finTwoArrowEquiv ℤ).symm.tsum_eq (fun x ↦ torsionWeightOneTerm N a x z -
      (N : ℂ)⁻¹ * torsionWeightOneTerm N (N • a) x z)
  rw [← total, hF.tsum_prod]
  refine hF.prod.hasSum.congr_fun fun c ↦ ?_
  have h := (hasSum_symmetric_inv_cot ((c : ℂ)*z + ((a 0 : ℂ)*z+a 1)/N)).sub
    (hasSum_symmetric_inv_cot ((c : ℂ)*z))
  have h' := (hasSum_symmetric_inv_cot ((c : ℂ)*z + ((a 0 : ℂ)*z+a 1))).sub
    (hasSum_symmetric_inv_cot ((c : ℂ)*z))
  symm
  apply tendsto_nhds_unique ((hF.prod_factor c).hasSum.mono_left (symmetricIco ℤ).le_atTop)
  exact ((h.mul_left _).sub (h'.mul_left _)).congr_fun (fun d ↦ corrected_term a z c d)

/-- The positive Lambert row at the indicated Fourier frequency. -/
def torsionWeightOneLambert (N : ℕ) [NeZero N] (c : ℕ+) (b : ZMod N) (z : ℍ) : ℂ :=
  ∑' m : ℕ+, ZMod.stdAddChar (b * (m : ZMod N)) * Function.Periodic.qParam N z ^ ((c : ℕ)*m)

theorem cotRow_pos_lambert (N : ℕ) [NeZero N] (c : ℕ+) (b : ℤ) (z : ℍ) :
    cotRow (((c : ℂ)*z+b)/N) = -π * Complex.I -
      2 * π * Complex.I * torsionWeightOneLambert N c b z := by
  let w : ℍ := ⟨((c : ℂ)*z+b)/N, by simpa using
    (div_pos (mul_pos (Nat.cast_pos.mpr c.pos) z.2) (Nat.cast_pos.mpr (NeZero.pos N)) : (0:ℝ) < _)⟩
  have he (m : ℕ+) : Complex.exp (2 * π * Complex.I * w) ^ (m : ℕ) =
      ZMod.stdAddChar ((b : ZMod N) * (m : ZMod N)) * Function.Periodic.qParam N z ^ ((c : ℕ)*m) := by
    rw [show (b : ZMod N) * (m : ZMod N) = ((b * (m : ℤ) : ℤ) : ZMod N) by push_cast; rfl,
      ZMod.stdAddChar_coe, Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    dsimp [w]
    push_cast
    ring
  have hs := summable_geometric_of_norm_lt_one (UpperHalfPlane.norm_exp_two_pi_I_lt_one w)
  change π * Complex.cot (π*w) = _
  rw [pi_mul_cot_pi_q_exp, hs.tsum_eq_zero_add, ← tsum_pnat_eq_tsum_succ]
  simp only [pow_zero, torsionWeightOneLambert, he]
  ring

theorem cotRow_neg_lambert (N : ℕ) [NeZero N] (c : ℕ+) (b : ℤ) (z : ℍ) :
    cotRow ((-(c : ℂ)*z+b)/N) = π * Complex.I +
      2 * π * Complex.I * torsionWeightOneLambert N c (-b) z := by
  have h := congrArg Neg.neg (cotRow_pos_lambert N c (-b) z)
  rw [show (-(c : ℂ)*z+b)/N = -(((c : ℂ)*z+(-b : ℤ))/N) by push_cast; ring]
  simpa [cotRow, Complex.cot, mul_neg, Int.cast_neg, div_neg, add_comm] using h

end WeightTwoCusps.Eisenstein
