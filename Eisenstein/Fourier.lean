module

public import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.PowerSeries.Expand

/-! # Character Eisenstein series at infinity

We use the normalization with first coefficient one before dilation. In TauCeti's
argument order, `ψ` is evaluated on the complementary divisor and `φ` on the
weighted divisor. The period is one at every level.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open DirichletCharacter UpperHalfPlane Function Filter
open scoped Topology Manifold

variable {u v : ℕ} [NeZero u] [NeZero v]
variable (k : ℕ+) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- The constant at infinity. Weight one is symmetric in the two characters. -/
def constantTerm : ℂ :=
  (if u = 1 then -φ.generalizedBernoulli k / (2 * (k : ℕ)) else 0) +
  (if (k : ℕ) = 1 ∧ v = 1 then -ψ.generalizedBernoulli 1 / 2 else 0)

/-- Fourier coefficients of the dilation by `t`, including its unchanged constant. -/
def fourierCoeff (t : ℕ+) (n : ℕ) : ℂ :=
  if n = 0 then constantTerm k ψ φ else
    if (t : ℕ) ∣ n then twistedDivisorSum (k - 1) ψ φ (n / t) else 0

@[simp] theorem fourierCoeff_zero (t : ℕ+) :
    fourierCoeff k ψ φ t 0 = constantTerm k ψ φ := by simp [fourierCoeff]

@[simp] theorem fourierCoeff_mul (t : ℕ+) {m : ℕ} (hm : m ≠ 0) :
    fourierCoeff k ψ φ t (t * m) = twistedDivisorSum (k - 1) ψ φ m := by
  simp [fourierCoeff, t.ne_zero, hm]

theorem fourierCoeff_of_not_dvd {t : ℕ+} {n : ℕ} (h : ¬ (t : ℕ) ∣ n) :
    fourierCoeff k ψ φ t n = 0 := by
  have hn : n ≠ 0 := fun hn ↦ h (hn ▸ dvd_zero _)
  simp [fourierCoeff, h, hn]

@[simp] theorem fourierCoeff_self (t : ℕ+) : fourierCoeff k ψ φ t t = 1 := by
  simpa using fourierCoeff_mul k ψ φ t one_ne_zero

/-- In weight one the two characters can exchange places, also at the constant term. -/
theorem fourierCoeff_one_swap (t : ℕ+) (n : ℕ) :
    fourierCoeff 1 ψ φ t n = fourierCoeff 1 φ ψ t n := by
  have hs (m : ℕ) : twistedDivisorSum 0 ψ φ m = twistedDivisorSum 0 φ ψ m := by
    simp only [twistedDivisorSum_apply, pow_zero, mul_one]
    let f (i j : ℕ) := ψ i * φ j
    calc
      _ = ∑ d ∈ m.divisors, f d (m / d) :=
        (Nat.sum_divisorsAntidiagonal' f).symm.trans (Nat.sum_divisorsAntidiagonal f)
      _ = _ := by simp only [f, mul_comm]
  by_cases hn : n = 0
  · simp [hn, constantTerm, add_comm]
  · simp [fourierCoeff, hn, hs]

/-- The standard polynomial bound gives convergence throughout the open unit disc,
including in weights one and two. -/
theorem norm_fourierCoeff_le (t : ℕ+) {n : ℕ} (hn : n ≠ 0) :
    ‖fourierCoeff k ψ φ t n‖ ≤ (n : ℝ) ^ (k : ℕ) := by
  rw [fourierCoeff, ite_eq_right hn]
  split_ifs
  · apply (TauCeti.norm_twistedDivisorSum_le _ _ _ _).trans
    have h := ArithmeticFunction.sigma_le_pow_succ ((k : ℕ) - 1) (n / t)
    rw [Nat.sub_add_cancel k.pos] at h
    rw [ArithmeticFunction.sigma_apply] at h
    exact_mod_cast h.trans (Nat.pow_le_pow_left (Nat.div_le_self n t) (k : ℕ))
  · simp

/-- The Fourier series converges absolutely at each point of the upper half-plane. -/
theorem summable_fourierCoeff (t : ℕ+) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n ↦ fourierCoeff k ψ φ t n * q ^ n := by
  apply Summable.of_norm_bounded_eventually
    (summable_norm_pow_mul_geometric_of_norm_lt_one (k : ℕ) hq)
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  simp only [norm_mul, norm_pow]
  gcongr
  simpa using norm_fourierCoeff_le k ψ φ t hn

/-- The period-one, first-coefficient-normalized character Eisenstein series
`E_k^{ψ,φ}(tz)`, for positive integral weight and parity-compatible characters.
Its natural level is `tuv`. At weight two the undilated trivial pair gives
`-E₂/24`; the modular correction is provided separately. -/
def series (t : ℕ+) (_hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ)) (z : ℍ) : ℂ :=
  ∑' n, fourierCoeff k ψ φ t n * Periodic.qParam 1 z ^ n

variable (t : ℕ+) (hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ))

theorem periodic_series : Periodic (series k ψ φ t hpar ∘ ofComplex) (1 : ℝ) := by
  apply periodic_comp_ofComplex
  intro z
  simp only [series, coe_vadd, Periodic.qParam, Complex.ofReal_one, div_one, mul_add,
    mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

private theorem one_le_fourierRadius :
    1 ≤ (FormalMultilinearSeries.ofScalars ℂ (fourierCoeff k ψ φ t)).radius := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  lift r to NNReal using hr.ne_top
  apply FormalMultilinearSeries.le_radius_of_summable
  simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, NNReal.abs_eq]
    using (summable_fourierCoeff k ψ φ t (q := (r : ℝ)) (by simpa using hr)).norm

theorem hasSum_series (z : ℍ) :
    HasSum (fun n ↦ fourierCoeff k ψ φ t n • Periodic.qParam 1 z ^ n)
      (series k ψ φ t hpar z) :=
  (summable_fourierCoeff k ψ φ t (Periodic.norm_qParam_lt_one one_pos z.im_pos)).hasSum

/-- The cusp function extends analytically across the origin of the q-disc. -/
theorem analyticAt_cuspFunction_series :
    AnalyticAt ℂ (cuspFunction 1 (series k ψ φ t hpar)) 0 := by
  let c := fourierCoeff k ψ φ t
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hr : 1 ≤ p.radius := one_le_fourierRadius k ψ φ t
  have hp := p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)
  have hc : AnalyticAt ℂ p.sum 0 := hp.hasFPowerSeriesAt.analyticAt
  let f := series k ψ φ t hpar
  have heq : cuspFunction 1 f =ᶠ[𝓝[≠] (0 : ℂ)] p.sum := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hb
    have him := Periodic.im_invQParam_pos_of_norm_lt_one one_pos (mem_ball_zero_iff.mp hb) hq
    rw [cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ hq]
    simp only [Function.comp_apply, f, series, ofComplex_apply_of_im_pos him,
      Periodic.qParam_right_inv one_ne_zero hq]
    exact (FormalMultilinearSeries.ofScalars_sum_eq c q).symm
  have h0 : cuspFunction 1 f 0 = p.sum 0 := by
    rw [cuspFunction, Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
    exact (hc.continuousAt.continuousWithinAt.tendsto.congr' heq.symm).limUnder_eq
  have hall : cuspFunction 1 f =ᶠ[𝓝 0] p.sum := by
    rw [← nhdsNE_sup_pure (0 : ℂ)]
    exact Filter.eventually_sup.mpr ⟨heq, Filter.eventually_pure.mpr h0⟩
  exact hc.congr hall.symm

/-- The actual Taylor coefficients of Mathlib's cusp function agree with the
arithmetic formula, in every positive weight. -/
theorem qExpansion_series_coeff (n : ℕ) :
    (qExpansion 1 (series k ψ φ t hpar)).coeff n = fourierCoeff k ψ φ t n := by
  let : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, Function.injective_id⟩
  exact (UpperHalfPlane.qExpansion_coeff_unique (h := 1) (c := fourierCoeff k ψ φ t)
    (series k ψ φ t hpar) one_pos (analyticAt_cuspFunction_series k ψ φ t hpar)
    (hasSum_series k ψ φ t hpar) n).symm

theorem valueAtInfty_series : valueAtInfty (series k ψ φ t hpar) = constantTerm k ψ φ := by
  rw [← UpperHalfPlane.qExpansion_coeff_zero one_pos
    (analyticAt_cuspFunction_series k ψ φ t hpar) (periodic_series k ψ φ t hpar),
    qExpansion_series_coeff, fourierCoeff_zero]

/-- The entire period-one q-expansion as a formal power series. -/
theorem qExpansion_series :
    qExpansion 1 (series k ψ φ t hpar) = PowerSeries.mk (fourierCoeff k ψ φ t) := by
  ext n
  rw [qExpansion_series_coeff, PowerSeries.coeff_mk]

/-- Level raising substitutes `q^t` for `q`, including in small weights. -/
theorem qExpansion_series_dilate :
    qExpansion 1 (series k ψ φ t hpar) =
      (qExpansion 1 (series k ψ φ 1 hpar)).expand t t.ne_zero := by
  ext n
  rw [PowerSeries.coeff_expand, qExpansion_series_coeff, qExpansion_series_coeff]
  by_cases hn : n = 0
  · simp [hn]
  · by_cases h : (t : ℕ) ∣ n
    · have hm : n / t ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨t.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h⟩
      simp [fourierCoeff, hn, h, hm]
    · simp [fourierCoeff, hn, h]

/-- Holomorphy on the entire upper half-plane, also in weights one and two. -/
theorem mdifferentiable_series : MDiff (series k ψ φ t hpar) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fourierCoeff k ψ φ t)
  have hr : 1 ≤ p.radius := one_le_fourierRadius k ψ φ t
  have hfun : series k ψ φ t hpar = p.sum ∘ Periodic.qParam 1 ∘ ((↑) : ℍ → ℂ) := by
    funext z
    exact (FormalMultilinearSeries.ofScalars_sum_eq (fourierCoeff k ψ φ t)
      (Periodic.qParam 1 z)).symm
  rw [hfun]
  intro z
  have hq := Periodic.norm_qParam_lt_one one_pos z.im_pos
  have hb : Periodic.qParam 1 z ∈ Metric.eball (0 : ℂ) p.radius := by
    apply Metric.eball_subset_eball hr
    simpa [← ENNReal.coe_one, Metric.eball_coe] using hq
  have ha := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).analyticAt_of_mem hb
  exact ha.differentiableAt.mdifferentiableAt.comp z
    (((Periodic.differentiable_qParam (h := 1) (z : ℂ)).mdifferentiableAt).comp z
      (UpperHalfPlane.mdifferentiable_coe z))

/-- The Eisenstein series attached to a single nebentypus `χ` modulo `N` uses
the modulus-one character on the complementary divisor. -/
def ofCharacter {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ (-1) = (-1 : ℂ) ^ (k : ℕ)) : ℍ → ℂ :=
  series k (1 : DirichletCharacter ℂ 1) χ 1
    (by rw [MulChar.one_apply isUnit_one.neg, one_mul]; exact hχ)

theorem qExpansion_ofCharacter_coeff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ (-1) = (-1 : ℂ) ^ (k : ℕ)) (n : ℕ) :
    (qExpansion 1 (ofCharacter k χ hχ)).coeff n =
      fourierCoeff k (1 : DirichletCharacter ℂ 1) χ 1 n :=
  qExpansion_series_coeff ..

open Classical in
/-- The Eisenstein series for one character at any integral weight. Positive
weights use the pair `(1, χ)`. At weight zero the trivial character gives the
constant modular form one. Negative weights and incompatible parity give zero. -/
def eisensteinSeries {N : ℕ} [NeZero N] (k : ℤ) (χ : DirichletCharacter ℂ N) : ℍ → ℂ :=
  match k with
  | .negSucc _ => 0
  | .ofNat 0 => if χ = 1 then 1 else 0
  | .ofNat (j + 1) =>
    if hχ : χ (-1) = (-1 : ℂ) ^ (j + 1) then ofCharacter ⟨j + 1, Nat.succ_pos _⟩ χ hχ else 0

theorem qExpansion_eisensteinSeries_pos {N : ℕ} [NeZero N] (j : ℕ)
    (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (qExpansion 1 (eisensteinSeries (Int.ofNat (j + 1)) χ)).coeff n =
      if χ (-1) = (-1 : ℂ) ^ (j + 1) then
        fourierCoeff ⟨j + 1, Nat.succ_pos _⟩ (1 : DirichletCharacter ℂ 1) χ 1 n else 0 := by
  by_cases h : χ (-1) = (-1 : ℂ) ^ (j + 1)
  · simpa only [eisensteinSeries, dite_eq_left h, ite_eq_left h] using
      qExpansion_ofCharacter_coeff ⟨j + 1, Nat.succ_pos _⟩ χ h n
  · simp [eisensteinSeries, h, UpperHalfPlane.qExpansion_zero]

open Classical in
theorem qExpansion_eisensteinSeries_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    qExpansion 1 (eisensteinSeries 0 χ) = if χ = 1 then 1 else 0 := by
  unfold eisensteinSeries
  split_ifs <;> simp [UpperHalfPlane.qExpansion_one, UpperHalfPlane.qExpansion_zero]

@[simp] theorem qExpansion_eisensteinSeries_neg {N : ℕ} [NeZero N]
    (j : ℕ) (χ : DirichletCharacter ℂ N) :
    qExpansion 1 (eisensteinSeries (.negSucc j) χ) = 0 := UpperHalfPlane.qExpansion_zero 1

open Classical in
/-- Coefficient extraction without first splitting the integer weight into constructors. -/
theorem qExpansion_eisensteinSeries_coeff {N : ℕ} [NeZero N] (k : ℤ)
    (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (qExpansion 1 (eisensteinSeries k χ)).coeff n =
      if hk : 0 < k.toNat then
        if χ (-1) = (-1 : ℂ) ^ k.toNat then
          fourierCoeff ⟨k.toNat, hk⟩ (1 : DirichletCharacter ℂ 1) χ 1 n else 0
      else if k = 0 ∧ χ = 1 ∧ n = 0 then 1 else 0 := by
  cases k with
  | negSucc j => simp
  | ofNat j =>
    cases j with
    | zero =>
      by_cases h : χ = 1 <;> simp [qExpansion_eisensteinSeries_zero, h, PowerSeries.coeff_one]
    | succ j =>
      rw [qExpansion_eisensteinSeries_pos]
      simp

end WeightTwoCusps.Eisenstein
