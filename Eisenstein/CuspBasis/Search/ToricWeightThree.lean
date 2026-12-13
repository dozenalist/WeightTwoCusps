module

public import Eisenstein.CuspBasis.Search.ToricLValue
import all Eisenstein.CuspBasis.Search.ToricLValue
import TauCeti.NumberTheory.ModularForms.Newforms.PeterssonAdjoint
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.ModularForms.Parity
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Module

/-!
# Nonvanishing of the upper endpoint in weight three

For a weight three newform the nebentypus is odd. Its Hecke eigenvalues at
primes congruent to −1 modulo the level are therefore purely imaginary.
In a Cauchy–Schwarz bound on the Euler product those primes save a factor
whose product diverges at the boundary. This rules out a zero there.
-/

public noncomputable section

open UpperHalfPlane CongruenceSubgroup HeckeRing.GL2
open Filter Topology ArithmeticFunction Finset ComplexConjugate
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N : ℕ} [NeZero N]

/-- A simple pole of the von Mangoldt series forces divergence of the sum of
prime reciprocals. Indeed, the scaled terms at primes would be dominated by
their reciprocals and would converge to zero. -/
private theorem not_summable_prime_reciprocals {a : ZMod N} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod N) = a then 1 / (n : ℝ) else 0) := by
  intro h
  let v := vonMangoldt.residueClass a
  let F (s : ℝ) (n : ℕ) := (s - 1) * (v n / (n : ℝ) ^ s)
  have dom := h.add (vonMangoldt.summable_residueClass_non_primes_div a)
  have lim : Tendsto (fun s => ∑' n, F s n) (𝓝[>] 1) (𝓝 0) := by
    rw [← show (∑' _ : ℕ, (0 : ℝ)) = 0 from tsum_zero]
    apply tendsto_tsum_of_dominated_convergence (g := fun _ => 0) (f := F) dom
    · intro n
      by_cases hn : n = 0
      · simp [F, v, hn]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hc : ContinuousAt (fun s => F s n) 1 := by
        unfold F
        fun_prop (disch := positivity)
      simpa [F] using (hc.continuousWithinAt (s := Set.Ioi 1)).tendsto
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs n
    have nv : 0 ≤ v n := vonMangoldt.residueClass_nonneg a n
    have sn : 0 ≤ s - 1 := sub_nonneg.mpr hs.1.le
    change ‖F s n‖ ≤ (if n.Prime ∧ (n : ZMod N) = a then 1 / (n : ℝ) else 0) +
      (if n.Prime then 0 else v n) / (n : ℝ)
    rw [Real.norm_of_nonneg (show 0 ≤ F s n by unfold F; positivity)]
    by_cases hp : n.Prime
    · by_cases hn : (n : ZMod N) = a
      · have hn' : 0 < (n : ℝ) := by exact_mod_cast hp.pos
        have hv : v n = Real.log n := by
          simp [v, vonMangoldt.residueClass, hn, vonMangoldt_apply_prime hp]
        simp only [F, hv, hp, hn, and_self, ite_true, zero_div, add_zero]
        rw [← mul_div_assoc, ← Real.log_rpow hn']
        apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ s)).mpr
        have := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) ^ (s - 1) by positivity)
        rw [Real.rpow_sub_one hn'.ne'] at this ⊢
        rw [div_mul_eq_mul_div, one_mul]
        linarith
      · simp [F, v, vonMangoldt.residueClass, hp, hn]
    · simp only [hp, false_and, ite_false, zero_add, F]
      by_cases hn : n = 0
      · simp [hn, v]
      have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have higher := Real.rpow_le_rpow_of_exponent_le hn' hs.1.le
      rw [Real.rpow_one] at higher
      exact (mul_le_of_le_one_left (by positivity) (by linarith [hs.2] : s - 1 ≤ 1)).trans
        (div_le_div_of_nonneg_left nv (by positivity) higher)
  obtain ⟨C, low⟩ := vonMangoldt.LSeries_residueClass_lower_bound ha
  have hlim : Tendsto (fun s : ℝ => (N.totient : ℝ)⁻¹ - (s - 1) * C)
      (𝓝[>] 1) (𝓝 (N.totient : ℝ)⁻¹) := by
    simpa using (tendsto_const_nhds (x := (N.totient : ℝ)⁻¹)).sub
      ((show Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds).sub_const 1
        |>.mul_const C)
  have bound : (N.totient : ℝ)⁻¹ ≤ 0 := by
    apply le_of_tendsto_of_tendsto hlim lim
    filter_upwards [Ioc_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
    rw [show (∑' n, F s n) = (s - 1) * ∑' n, v n / (n : ℝ) ^ s from tsum_mul_left]
    have sp := sub_pos.mpr hs.1
    simpa only [mul_sub, mul_div_cancel₀ _ sp.ne'] using
      mul_le_mul_of_nonneg_left (low hs) sp.le
  exact (inv_pos.mpr (show 0 < (N.totient : ℝ) by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N))).not_ge bound

/-- Expand the squarefree part of an Euler product and dominate it by an
ordinary partial sum of the same nonnegative multiplicative function. -/
private theorem squarefree_prod_le (v : ℕ → ℝ) (pos : ∀ n, 0 ≤ v n) (one : v 1 = 1)
    (mul : ∀ {m n : ℕ}, m.Coprime n → v (m * n) = v m * v n)
    {B : ℝ} (bound : ∀ d, ∑ n ∈ range d, v n ≤ B) (S : Finset Nat.Primes) :
    ∏ p ∈ S, (1 + v p.val) ≤ B := by
  classical
  let w (T : Finset Nat.Primes) := ∏ p ∈ T, p.val
  have factors (T : Finset Nat.Primes) : (w T).primeFactors = T.image Subtype.val := by
    have eq : w T = ∏ p ∈ T.image Subtype.val, p :=
      (prod_image (f := fun n => n) Subtype.val_injective.injOn).symm
    rw [eq]
    exact Nat.primeFactors_prod fun p hp => by
      obtain ⟨q, _, rfl⟩ := mem_image.mp hp
      exact q.prop
  have inj : Function.Injective w := by
    intro T U h
    exact Finset.image_injective Subtype.val_injective (by rw [← factors, ← factors, h])
  have prod (T : Finset Nat.Primes) : (∏ p ∈ T, v p.val) = v (w T) := by
    induction T using Finset.induction_on with
    | empty => simp [w, one]
    | @insert a T ha ih =>
      have cop : a.val.Coprime (w T) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro p hp
        exact (Nat.coprime_primes a.prop p.prop).mpr (fun he => ha (Subtype.ext he ▸ hp))
      rw [prod_insert ha, ih, show w (insert a T) = a.val * w T from prod_insert ha, mul cop]
  simp_rw [prod_one_add, prod]
  rw [← sum_image inj.injOn]
  let D := S.powerset.image w
  apply le_trans _ (bound (D.sup id + 1))
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => pos i)
  exact fun n hn => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))

private def zetaSum (s : ℝ) := ∑' n : ℕ, 1 / (n : ℝ) ^ s

private theorem zeta_prod_le {s : ℝ} (hs : 1 < s) (S : Finset Nat.Primes) :
    ∏ p ∈ S, (1 + 1 / (p.val : ℝ) ^ s) ≤ zetaSum s := by
  apply squarefree_prod_le (fun n => 1 / (n : ℝ) ^ s) (fun n => by positivity)
    (by simp) _ _ S
  · intro m n _
    simp [Real.mul_rpow, mul_comm]
  · intro d
    exact Summable.sum_le_tsum (range d) (fun _ _ => by positivity)
      (Real.summable_one_div_nat_rpow.mpr hs)

/-- Partial summation turns the usual mean-square estimate into a zeta bound
uniformly on the open half-line. No pointwise Ramanujan bound is needed. -/
private theorem mean_square_prod_le (a : ℕ → ℂ) (zero : a 0 = 0) (one : a 1 = 1)
    (mul : ∀ {m n : ℕ}, m.Coprime n → a (m * n) = a m * a n)
    {C : ℝ} (hc : 0 ≤ C) (mean : ∀ d : ℕ, ∑ n ∈ range d, ‖a n‖ ^ 2 ≤ C * (d : ℝ) ^ 3)
    {s : ℝ} (hs : 1 < s) (S : Finset Nat.Primes) :
    ∏ p ∈ S, (1 + ‖a p.val / (p.val : ℂ)‖ ^ 2 * (1 / (p.val : ℝ) ^ s)) ≤
      (8 * C) * zetaSum s := by
  let b (n : ℕ) := 8 * C * (n : ℝ) ^ 2
  let w (n : ℕ) := 1 / (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ s)
  have base (d : ℕ) : ∑ n ∈ range d, ‖a n‖ ^ 2 ≤ ∑ n ∈ range d, b n := by
    by_cases hd : d < 2
    · interval_cases d <;> simp [zero, b]
    apply (mean d).trans
    replace hd : 2 ≤ d := le_of_not_gt hd
    induction d, hd using Nat.le_induction with
    | base => simp [sum_range_succ, b]; linarith
    | succ d hd ih =>
      rw [sum_range_succ]
      have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
      have diff : ((d : ℝ) + 1) ^ 3 ≤ (d : ℝ) ^ 3 + 8 * (d : ℝ) ^ 2 := by
        nlinarith
      simp only [b, Nat.cast_add, Nat.cast_one] at *
      linarith [mul_le_mul_of_nonneg_left diff hc]
  apply squarefree_prod_le (fun n => ‖a n / (n : ℂ)‖ ^ 2 * (1 / (n : ℝ) ^ s))
    (fun _ => by positivity) (by simp [one]) _ _ S
  · intro m n hmn
    rw [mul hmn, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      mul_div_mul_comm, norm_mul, mul_pow]
    simp only [one_div, mul_inv_rev]
    ring
  intro d
  have lhs (n : ℕ) : ‖a n / (n : ℂ)‖ ^ 2 * (1 / (n : ℝ) ^ s) = w n • ‖a n‖ ^ 2 := by
    rw [norm_div, Complex.norm_natCast, div_pow, smul_eq_mul]
    simp only [w, div_eq_mul_inv]
    ring
  simp_rw [lhs]
  calc
    _ ≤ ∑ n ∈ range d, w n • b n := by
      rw [sum_range_by_parts w _ d, sum_range_by_parts w b d]
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_left (base _) (by unfold w; positivity)
      apply sum_le_sum
      intro i _
      by_cases hi : i = 0
      · simp [hi, zero, b]
      have hi' : 0 < (i : ℝ) := by positivity
      have mono : w (i + 1) ≤ w i := by
        unfold w
        push_cast
        gcongr <;> linarith
      exact mul_le_mul_of_nonpos_left (base _) (sub_nonpos.mpr mono)
    _ = (8 * C) * ∑ n ∈ range d, 1 / (n : ℝ) ^ s := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      by_cases hn : n = 0
      · simp [hn, w, b, Real.zero_rpow (show s ≠ 0 by linarith)]
      simp only [smul_eq_mul, w, b]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Summable.sum_le_tsum (range d)
      (fun _ _ => by positivity) (Real.summable_one_div_nat_rpow.mpr hs)) (by positivity)

private theorem denominator_bound {z χ : ℂ} (hχ : ‖χ‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - z * t + χ * (t : ℂ) ^ 2‖ ^ 2 ≤
      (1 + ‖z‖ ^ 2 * t) * (1 + t) * (1 + t ^ 2) ^ 2 := by
  have tr : ‖1 - z * t + χ * (t : ℂ) ^ 2‖ ≤ (1 + ‖z‖ * t) * (1 + t ^ 2) := by
    apply (norm_add_le _ _).trans
    apply (add_le_add_left (norm_sub_le _ _) _).trans
    rw [norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg z) ht) (sq_nonneg t),
      mul_le_mul_of_nonneg_right hχ (sq_nonneg t)]
  apply (pow_le_pow_left₀ (norm_nonneg _) tr 2).trans
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [mul_nonneg ht (sq_nonneg (‖z‖ - 1))]

private theorem imaginary_denominator_bound {z : ℂ} (hz : z.re = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖1 - z * t + -1 * (t : ℂ) ^ 2‖ ^ 2 ≤ 1 + ‖z‖ ^ 2 * t := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, hz, sq]
  have h : t ^ 2 ≤ t := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg z.im),
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (h.trans ht'))]

private theorem odd_prime {p : ℕ} (f : Newform N 3) (hp : Nat.Prime p)
    (neg : (p : ZMod N) = -1) :
    f.dirichletLift p = -1 ∧ ((qExpansion 1 f.toCuspForm).coeff p / (p : ℂ)).re = 0 := by
  have cop : p.Coprime N := (ZMod.isUnit_iff_coprime p N).mp (neg ▸ isUnit_one.neg)
  have ch : f.dirichletLift p = -1 := by
    rw [f.dirichletLift_apply_of_coprime cop,
      show ZMod.unitOfCoprime p cop = -1 by ext; simpa using neg]
    norm_num [TauCeti.char_neg_one_of_mem_cuspFormCharSpace f.mem_charSpace f.ne_zero]
  refine ⟨ch, ?_⟩
  have h := f.toEigenformAwayFromLevel.eigenvalue_eq_mul_conj hp cop
  have co := f.toEigenformAwayFromLevel.qExpansion_coeff_eq_eigenvalue f.isNorm ⟨p, hp.pos⟩ cop
  rw [f.dirichletLift_apply_of_coprime cop] at ch
  rw [ch] at h
  have hr := congrArg Complex.re h
  simp only [neg_one_mul, Complex.neg_re, Complex.conj_re] at hr
  rw [PNat.mk_coe] at co
  rw [co, Complex.div_re]
  simp [show (f.eigenvalue ⟨p, hp.pos⟩ cop).re = 0 by linarith]

/-- The Euler denominator in the normalization with the absolute convergence
boundary at one. -/
private def denominator (f : Newform N 3) (s : ℝ) (p : Nat.Primes) : ℂ :=
  let t : ℝ := 1 / (p.val : ℝ) ^ s
  1 - ((qExpansion 1 f.toCuspForm).coeff p.val / (p.val : ℂ)) * (t : ℂ) +
    f.dirichletLift p.val * (t : ℂ) ^ 2

private theorem denominator_prod (f : Newform N 3) {s : ℝ} (hs : 1 < s) :
    HasProd (denominator f s) (ModularForm.L (by decide) f.toCuspForm ((s : ℂ) + 1))⁻¹ := by
  let a := fun n => (qExpansion 1 f.toCuspForm).coeff n
  let c := fun n : ℕ => f.dirichletLift n * (n : ℂ) ^ (3 - 1 : ℤ)
  let z : ℂ := (s : ℂ) + 1
  have hz : ((3 : ℤ) + 1 : ℝ) / 2 < z.re := by simp [z]; linarith
  have hmul {m n : ℕ} (_ : m ≠ 0) (_ : n ≠ 0) (h : m.Coprime n) :
      a (m * n) = a m * a n := by
    simpa [a] using f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one h
  have hrec (p : ℕ) (hp : p.Prime) (r : ℕ) :
      a (p ^ (r + 2)) = a p * a (p ^ (r + 1)) - c p * a (p ^ r) := by
    simpa [a, c, Newform.dirichletLift_def, ← mul_assoc] using
      f.toEigenform.qExpansion_coeff_prime_pow_add_two f.toEigenform_qExpansion_coeff_one hp r
  have habs := newform_abscissa_le (by decide) f
  have ha : LSeries.abscissaOfAbsConv a < z.re := habs.trans_lt (by exact_mod_cast hz)
  have ext := CuspForm.hasEntireExtension_qExpansion_coeff (by decide) f.toCuspForm
  rw [strictWidthInfty_Gamma1] at ext
  obtain ⟨F, hF, hagree⟩ := ext.exists_extension
  have eq := CuspForm.eq_strictWidthInfty_cpow_mul_L f.toCuspForm (by decide) hF (fun {w} hw => by
    rw [strictWidthInfty_Gamma1]
    have hw' : ((3 : ℤ) + 1 : ℝ) / 2 < w.re := by linarith
    exact hagree (habs.trans_lt (by exact_mod_cast hw')))
  have hsF := congrFun eq z
  simp only [strictWidthInfty_Gamma1, Complex.ofReal_one, Complex.one_cpow, one_mul] at hsF
  rw [← hsF, hagree ha]
  have H := TauCeti.LSeries.LSeries_eulerProduct_hasProd_of_recurrence f.isNorm hmul hrec
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha)
  have H' := H.inv₀ (newform_LSeries_ne_zero f (LSeriesSummable_of_abscissaOfAbsConv_lt_re ha))
  simp only [inv_inv] at H'
  convert H' using 1
  funext p
  have hpos : (p.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have neg : (p.val : ℂ) ^ (-z) = ((1 / (p.val : ℝ) ^ s : ℝ) : ℂ) / p.val := by
    rw [Complex.cpow_neg, Complex.cpow_add _ _ hpos, Complex.cpow_one,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_natCast]
    simp [div_eq_mul_inv, mul_comm]
  rw [show -2 * z = ((2 : ℕ) : ℂ) * -z by push_cast; ring, Complex.cpow_nat_mul, neg]
  simp only [denominator, a, c, show (3 - 1 : ℤ) = ((2 : ℕ) : ℤ) by decide, zpow_natCast]
  field_simp

private theorem finite_bound (f : Newform N 3) {C : ℝ} (hc : 0 ≤ C)
    (mean : ∀ d : ℕ, ∑ n ∈ range d, ‖(qExpansion 1 f.toCuspForm).coeff n‖ ^ 2 ≤
      C * (d : ℝ) ^ 3)
    {s : ℝ} (hs : 1 < s) (S : Finset Nat.Primes) :
    ‖∏ p ∈ S, denominator f s p‖ ^ 2 *
      (∑ p ∈ S, if (p.val : ZMod N) = -1 then 1 / (p.val : ℝ) ^ s else 0) ≤
      (8 * C) * zetaSum s * zetaSum s * zetaSum 2 ^ 2 := by
  let a (n : ℕ) := (qExpansion 1 f.toCuspForm).coeff n
  let t (p : Nat.Primes) := 1 / (p.val : ℝ) ^ s
  let u (p : Nat.Primes) := 1 / (p.val : ℝ) ^ (2 : ℝ)
  let w (p : Nat.Primes) := if (p.val : ZMod N) = -1 then t p else 0
  let v (p : Nat.Primes) := 1 + ‖a p.val / (p.val : ℂ)‖ ^ 2 * t p
  have ht (p : Nat.Primes) : 0 ≤ t p := by unfold t; positivity
  have hu (p : Nat.Primes) : 0 ≤ u p := by unfold u; positivity
  have hw (p : Nat.Primes) : 0 ≤ w p := by
    unfold w
    split
    · exact ht p
    · exact le_rfl
  have hv (p : Nat.Primes) : 0 ≤ v p := by unfold v; have := ht p; positivity
  have key (p : Nat.Primes) :
      ‖denominator f s p‖ ^ 2 * (1 + w p) ≤ v p * (1 + t p) * (1 + u p) ^ 2 := by
    have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.one_le
    have hle : t p ≤ 1 / (p.val : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le hp hs.le
    have small : t p ≤ 1 := hle.trans (one_div_le_one_div_of_le one_pos hp |>.trans_eq (by simp))
    have hsquare : t p ^ 2 ≤ u p := by
      unfold u
      rw [Real.rpow_two, ← one_pow 2 (M := ℝ), ← div_pow]
      exact pow_le_pow_left₀ (ht _) hle _
    have htp := ht p
    have hvp := hv p
    by_cases neg : (p.val : ZMod N) = -1
    · obtain ⟨hχ, hz⟩ := odd_prime f p.prop neg
      have e : ‖denominator f s p‖ ^ 2 ≤ v p := by
        unfold denominator
        rw [hχ]
        exact imaginary_denominator_bound hz htp small
      rw [show w p = t p from ite_eq_left neg]
      exact (mul_le_mul_of_nonneg_right e (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [hu p])))
    · rw [show w p = 0 from ite_eq_right neg, add_zero, mul_one]
      apply (denominator_bound (z := a p.val / (p.val : ℂ))
        (f.dirichletLift.norm_le_one p.val) htp).trans
      change v p * (1 + t p) * (1 + t p ^ 2) ^ 2 ≤ _
      gcongr
  have sum (T : Finset Nat.Primes) : 1 + ∑ p ∈ T, w p ≤ ∏ p ∈ T, (1 + w p) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [sum_insert hp, prod_insert hp]
      have h := mul_nonneg (hw p) (sum_nonneg (s := T) (fun q _ => hw q))
      exact le_trans (by linarith) (mul_le_mul_of_nonneg_left ih (by linarith [hw p]))
  have hmul {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
    simpa [a] using f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one h
  have hzero : a 0 = 0 := CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  have first := mean_square_prod_le a hzero f.isNorm hmul hc mean hs S
  have hsZ : 0 ≤ zetaSum s := tsum_nonneg (fun _ => by positivity)
  apply (mul_le_mul_of_nonneg_left (show ∑ p ∈ S, w p ≤ ∏ p ∈ S, (1 + w p) by
    linarith [sum S]) (sq_nonneg _)).trans
  rw [norm_prod, ← prod_pow, ← prod_mul_distrib]
  apply (prod_le_prod₀ (fun p _ => mul_nonneg (sq_nonneg _) (by linarith [hw p]))
    (fun p _ => key p)).trans
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow]
  apply mul_le_mul _ (pow_le_pow_left₀ (prod_nonneg (fun p _ => by linarith [hu p]))
    (zeta_prod_le (show (1 : ℝ) < 2 by norm_num) S) _) (sq_nonneg _) (by positivity)
  exact mul_le_mul first (zeta_prod_le hs S)
    (prod_nonneg (fun p _ => by linarith [ht p])) (by positivity)

private theorem reciprocal_bound (f : Newform N 3) {C : ℝ} (hc : 0 ≤ C)
    (mean : ∀ d : ℕ, ∑ n ∈ range d, ‖(qExpansion 1 f.toCuspForm).coeff n‖ ^ 2 ≤
      C * (d : ℝ) ^ 3)
    {s : ℝ} (hs : 1 < s) (T : Finset ℕ) :
    (∑ n ∈ T, if n.Prime ∧ (n : ZMod N) = -1 then 1 / (n : ℝ) ^ s else 0) ≤
      (8 * C) * (‖ModularForm.L (by decide) f.toCuspForm ((s : ℂ) + 1)‖ * zetaSum s) ^ 2 *
        zetaSum 2 ^ 2 := by
  let L := ModularForm.L (by decide) f.toCuspForm ((s : ℂ) + 1)
  let w (n : ℕ) := if (n : ZMod N) = -1 then 1 / (n : ℝ) ^ s else 0
  have hn : L ≠ 0 := newform_L_ne_zero_of_re_gt f (by decide) (by simp; linarith)
  have H : Tendsto (fun S : Finset Nat.Primes => ∏ p ∈ S, denominator f s p)
      atTop (𝓝 L⁻¹) := denominator_prod f hs
  have lim := (H.norm.pow 2).mul_const (∑ p ∈ T.subtype Nat.Prime, w p.val)
  have key : ‖L⁻¹‖ ^ 2 * (∑ p ∈ T.subtype Nat.Prime, w p.val) ≤
      (8 * C) * zetaSum s * zetaSum s * zetaSum 2 ^ 2 := by
    apply le_of_tendsto lim
    filter_upwards [eventually_ge_atTop (T.subtype Nat.Prime)] with S hS
    apply le_trans _ (finite_bound f hc mean hs S)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply sum_le_sum_of_subset_of_nonneg hS
    intro p _ _
    unfold w
    split <;> positivity
  rw [norm_inv, inv_pow, inv_mul_le_iff₀ (by positivity), sum_subtype_eq_sum_filter,
    sum_filter] at key
  have heq (n : ℕ) :
      (if n.Prime ∧ (n : ZMod N) = -1 then 1 / (n : ℝ) ^ s else 0) =
      (if n.Prime then w n else 0) := by
    by_cases hp : n.Prime <;> simp [hp, w]
  simp_rw [heq]
  exact key.trans_eq (by unfold L; ring)

/-- In weight three the upper endpoint lies exactly on the boundary of absolute
convergence. A zero there would bound every finite sum of reciprocals of primes
congruent to −1 modulo the level by the same constant. -/
theorem newform_L_two_ne_zero {N : ℕ} [NeZero N] (f : Newform N 3) :
    ModularForm.L (by decide) f.toCuspForm 2 ≠ 0 := by
  intro hzero
  obtain ⟨C, mean⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le
    (k := 3) f.toCuspForm
  rw [strictWidthInfty_Gamma1] at mean
  have hc : 0 ≤ C := by
    simpa using (sum_nonneg (fun n _ => sq_nonneg _)).trans (mean 1)
  obtain ⟨B, hB, hb⟩ :=
    ((CuspForm.differentiable_L (by decide) f.toCuspForm) 2).isBigO_sub.exists_pos
  have lim : Tendsto (fun s : ℝ => (s : ℂ) + 1) (𝓝[>] 1) (𝓝 2) := by
    simpa [one_add_one_eq_two] using
      ((Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto.add_const
        (1 : ℂ))
  apply not_summable_prime_reciprocals (a := (-1 : ZMod N)) isUnit_one.neg
  apply summable_of_sum_le (c := 8 * C * (B * 2) ^ 2 * zetaSum 2 ^ 2)
  · intro n
    simp only [Pi.zero_apply]
    split <;> positivity
  intro T
  have series : Tendsto
      (fun s : ℝ => ∑ n ∈ T, if n.Prime ∧ (n : ZMod N) = -1 then 1 / (n : ℝ) ^ s else 0)
      (𝓝[>] 1) (𝓝 (∑ n ∈ T, if n.Prime ∧ (n : ZMod N) = -1 then 1 / (n : ℝ) else 0)) := by
    apply tendsto_finsetSum
    intro n _
    by_cases hn : n.Prime ∧ (n : ZMod N) = -1
    · simp only [hn]
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn.1.pos
      have c : ContinuousAt (fun s : ℝ => 1 / (n : ℝ) ^ s) 1 := by
        fun_prop (disch := positivity)
      simpa using (c.continuousWithinAt (s := Set.Ioi 1)).tendsto
    · simp [hn]
  apply le_of_tendsto series
  filter_upwards [self_mem_nhdsWithin, lim.eventually hb.bound,
    tendsto_sub_mul_tsum_nat_rpow.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
    with s hs hL hZ
  have hs' : 1 < s := hs
  simp only [hzero, sub_zero, show (s : ℂ) + 1 - 2 = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs'.le)] at hL
  have zpos : 0 ≤ zetaSum s := tsum_nonneg fun _ => by positivity
  apply (reciprocal_bound f hc mean hs' T).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_mul_of_nonneg_right hL zpos).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_of_lt hZ) hB.le

/-- The critical value used by the period argument in every weight at least three. -/
theorem newform_L_one_ne_zero_of_three_le {N : ℕ} [NeZero N] {k : ℤ} (hk : 3 ≤ k)
    (f : Newform N k) : ModularForm.L (by omega : 0 < k) f.toCuspForm 1 ≠ 0 := by
  rcases hk.eq_or_lt with rfl | h
  · apply newform_L_one_ne_zero_of_conj
    rw [show (((3 : ℤ) : ℂ) - 1) = 2 by norm_num]
    exact newform_L_two_ne_zero f.conj
  · exact newform_L_one_ne_zero (by omega) f

end WeightTwoCusps.Eisenstein.CuspBasis.Search
