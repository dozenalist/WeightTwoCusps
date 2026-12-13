module

public import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
public import TauCeti.NumberTheory.ModularForms.Newforms.Conjugate
import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Algebra.Order.Chebyshev

/-! # Nonvanishing of the upper critical value in the absolute convergence region -/

public noncomputable section
open UpperHalfPlane CongruenceSubgroup HeckeRing.GL2
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- In an absolutely convergent Dirichlet series, the prime-power tails form an
absolutely summable family over the primes. Nonzero local factors then give a nonzero product. -/
private theorem primePowerProduct_ne_zero {v : ℕ → ℂ} (h₁ : v 1 = 1) (hv : Summable v)
    (hne : ∀ p : Nat.Primes, ∑' r : ℕ, v (p.val ^ r) ≠ 0) :
    ∏' p : Nat.Primes, (∑' r : ℕ, v (p.val ^ r)) ≠ 0 := by
  let tail (p : Nat.Primes) := ∑' r : ℕ, v (p.val ^ (r + 1))
  have hinj : Function.Injective (fun z : Nat.Primes × ℕ => z.1.val ^ (z.2 + 1)) := by
    rintro ⟨p, i⟩ ⟨q, j⟩ e
    obtain ⟨ep, ei⟩ := p.prop.pow_inj q.prop e
    exact Prod.ext (Subtype.ext ep) ei
  have habs := hv.norm.comp_injective hinj
  have local_sum (p : Nat.Primes) : Summable (fun r : ℕ => v (p.val ^ r)) :=
    hv.comp_injective (Nat.pow_right_injective p.prop.two_le)
  have htail (p : Nat.Primes) : (∑' r : ℕ, v (p.val ^ r)) = 1 + tail p := by
    rw [(local_sum p).tsum_eq_zero_add]
    simp [tail, h₁]
  simp_rw [htail] at hne ⊢
  apply tprod_one_add_ne_zero_of_summable hne
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ habs.prod
  intro p
  exact norm_tsum_le_tsum_norm ((local_sum p).comp_injective
    (show Function.Injective (fun r : ℕ => r + 1) from fun _ _ h => Nat.succ.inj h)).norm

/-- The quadratic Hecke recurrence prevents a vanishing local sum at any point
of absolute convergence of the Fourier-coefficient Dirichlet series. -/
private theorem newform_LSeries_ne_zero {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k)
    {s : ℂ} (hsum : LSeriesSummable (fun n => (qExpansion 1 f.toCuspForm).coeff n) s) :
    LSeries (fun n => (qExpansion 1 f.toCuspForm).coeff n) s ≠ 0 := by
  let a (n : ℕ) := (qExpansion 1 f.toCuspForm).coeff n
  let c (p : ℕ) := f.dirichletLift p * (p : ℂ) ^ (k - 1)
  have h₁ : a 1 = 1 := f.isNorm
  change LSeriesSummable a s at hsum
  have hrec (p : Nat.Primes) (r : ℕ) :
      a (p.val ^ (r + 2)) = a p.val * a (p.val ^ (r + 1)) - c p.val * a (p.val ^ r) := by
    simpa [a, c, HeckeRing.GL2.Newform.dirichletLift_def, ← mul_assoc] using
      f.toEigenform.qExpansion_coeff_prime_pow_add_two f.toEigenform_qExpansion_coeff_one p.prop r
  have key (p : Nat.Primes) :=
    TauCeti.LSeries.localFactor_mul_tsum_term_prime_pow_eq_one_of_recurrence (s := s)
      h₁ p (hrec p) (hsum.comp_injective (Nat.pow_right_injective p.prop.two_le))
  have h := primePowerProduct_ne_zero (v := LSeries.term a s) (by simp [h₁]) hsum
    (fun p => right_ne_zero_of_mul_eq_one (key p))
  simp_rw [fun p => eq_inv_of_mul_eq_one_right (key p)] at h
  have hmul {m n : ℕ} (_ : m ≠ 0) (_ : n ≠ 0) (h : m.Coprime n) :
      a (m * n) = a m * a n := by
    simpa [a] using f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one h
  exact (TauCeti.LSeries.LSeries_eulerProduct_tprod_of_recurrence h₁ hmul
    (fun p hp r => hrec ⟨p, hp⟩ r) hsum) ▸ h

private theorem meanAbsBound {n : ℕ} (a : ℕ → ℂ) (C : ℝ)
    (bound : ∀ M : ℕ, ∑ j ∈ Finset.range M, ‖a j‖ ^ 2 ≤ C * (M : ℝ) ^ n) :
    (fun M : ℕ => ∑ j ∈ Finset.Icc 1 M, ‖a j‖) =O[Filter.atTop]
      fun M : ℕ => (M : ℝ) ^ (((n : ℝ) + 1) / 2) := by
  refine Asymptotics.isBigO_of_le' (c := Real.sqrt (|C| * 2 ^ n)) _ fun M => ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mp
  have hi : Finset.Icc 1 M ⊆ Finset.range (2 * M) := by
    intro i h
    obtain ⟨low, high⟩ := Finset.mem_Icc.mp h
    exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ j ∈ Finset.Icc 1 M, ‖a j‖ ^ 2) ≤ C * ((2 * M : ℕ) : ℝ) ^ n :=
    (Finset.sum_le_sum_of_subset_of_nonneg hi (fun j _ _ => sq_nonneg _)).trans (bound _)
  have hr : ((M : ℝ) ^ (((n : ℝ) + 1) / 2)) ^ 2 = (M : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast
    rw [show ((n : ℝ) + 1) / 2 * 2 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [mul_pow, Real.sq_sqrt (by positivity), hr]
  calc
    _ ≤ ((Finset.Icc 1 M).card : ℝ) * ∑ j ∈ Finset.Icc 1 M, ‖a j‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (M : ℝ) * (|C| * (2 * (M : ℝ)) ^ n) := by
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      gcongr
      exact hsum.trans (by push_cast; gcongr; exact le_abs_self _)
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- The mean-square bound and Cauchy–Schwarz put the abscissa of absolute
convergence of a newform's Fourier coefficients at most `(k+1)/2`. -/
private theorem newform_abscissa_le {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k) (f : Newform N k) :
    LSeries.abscissaOfAbsConv (fun n => (qExpansion 1 f.toCuspForm).coeff n) ≤
      ((((k : ℝ) + 1) / 2 : ℝ) : EReal) := by
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  obtain ⟨C, bound⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le
    (k := w) f.toCuspForm
  rw [strictWidthInfty_Gamma1] at bound
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  push_cast at hy
  exact LSeriesSummable_of_sum_norm_bigO (meanAbsBound _ C bound) (by positivity) hy

/-- A normalized newform's L-function is nonzero throughout the half-plane
`Re(s) > (k+1)/2` supplied by the mean-square estimate. -/
theorem newform_L_ne_zero_of_re_gt {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k)
    (hk : 0 < k) {s : ℂ} (hs : ((k : ℝ) + 1) / 2 < s.re) :
    ModularForm.L hk f.toCuspForm s ≠ 0 := by
  have habs := newform_abscissa_le hk f
  have ha := habs.trans_lt (show ((((k : ℝ) + 1) / 2 : ℝ) : EReal) < s.re by exact_mod_cast hs)
  have ext := CuspForm.hasEntireExtension_qExpansion_coeff hk f.toCuspForm
  rw [strictWidthInfty_Gamma1] at ext
  obtain ⟨F, hF, hagree⟩ := ext.exists_extension
  have eq := CuspForm.eq_strictWidthInfty_cpow_mul_L f.toCuspForm hk hF (fun {z} hz => by
    rw [strictWidthInfty_Gamma1]
    have hz' : ((k : ℝ) + 1) / 2 < z.re := by linarith
    exact hagree (habs.trans_lt (by exact_mod_cast hz')))
  have hsF := congrFun eq s
  simp only [strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow, one_mul] at hsF
  rw [← hsF, hagree ha]
  exact newform_LSeries_ne_zero f (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha)

/-- The upper endpoint used in the Borisov–Gunnells period argument is inside this
half-plane in every integer weight at least four. -/
theorem newform_L_weight_sub_one_ne_zero {N : ℕ} [NeZero N] {k : ℤ} (hk : 4 ≤ k)
    (f : Newform N k) : ModularForm.L (by omega : 0 < k) f.toCuspForm ((k : ℂ) - 1) ≠ 0 := by
  apply newform_L_ne_zero_of_re_gt
  simp only [Complex.sub_re, Complex.intCast_re, Complex.one_re]
  have : (4 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- Fricke takes a newform of arbitrary nebentypus to a nonzero scalar times its
conjugate. Thus nonvanishing at the upper endpoint for the conjugate gives
nonvanishing at the lower endpoint for the given form. -/
theorem newform_L_one_ne_zero_of_conj {N : ℕ} [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : Newform N k) (hL : ModularForm.L hk f.conj.toCuspForm ((k : ℂ) - 1) ≠ 0) :
    ModularForm.L hk f.toCuspForm 1 ≠ 0 := by
  let d := N.toPNat (NeZero.pos N)
  have hd : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
  have upper : CuspForm.frickeCompletedL f.conj.toCuspForm d ((k : ℂ) - 1) ≠ 0 := by
    rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk]
    unfold ModularForm.L at hL
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hd)) (left_ne_zero_of_mul hL)
  have hscalar : f.frickePseudoEigenvalue ≠ 0 := fun h =>
    one_ne_zero (f.norm_frickePseudoEigenvalue.symm.trans (by simp [h]))
  have fe := CuspForm.frickeCompletedL_functional_equation_gamma1 f.toCuspForm hk ((k : ℂ) - 1)
  rw [sub_sub_cancel, f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul,
    CuspForm.frickeCompletedL_smul] at fe
  have lower : CuspForm.frickeCompletedL f.toCuspForm d 1 ≠ 0 := by
    change CuspForm.frickeCompletedL f.toCuspForm (N.toPNat _) 1 ≠ 0
    rw [fe]
    exact mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) (mul_ne_zero hscalar upper)
  rw [CuspForm.frickeCompletedL_eq_cpow_mul_Λ _ _ hk] at lower
  rw [ModularForm.L, Complex.Gammaℂ_one]
  exact mul_ne_zero (right_ne_zero_of_mul lower) (div_ne_zero two_ne_zero
    (div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))

/-- The critical value in Borisov–Gunnells, Proposition 5.4, for weights at least four. -/
theorem newform_L_one_ne_zero {N : ℕ} [NeZero N] {k : ℤ} (hk : 4 ≤ k)
    (f : Newform N k) : ModularForm.L (by omega : 0 < k) f.toCuspForm 1 ≠ 0 :=
  newform_L_one_ne_zero_of_conj (by omega) f (newform_L_weight_sub_one_ne_zero hk f.conj)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
