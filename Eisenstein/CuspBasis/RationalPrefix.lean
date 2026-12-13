module

public import Eisenstein.Tactic.ProductCoefficient
public import Eisenstein.Tactic.ProductEvaluation

/-! # Exact rational prefixes for products of principal Eisenstein factors

The analytic identities below reduce a whole prefix at once. In particular,
the exceptional weight-two factor uses its corrected series. Ordinary factors
use integer divisor sums and a single Bernoulli constant.
-/

@[expose] public section

namespace WeightTwoCusps.Eisenstein.Tactic

open UpperHalfPlane DirichletCharacter

/-- Evaluate the divisor sum using positive divisors up to a specified cutoff. -/
def divisorPowerSum (k n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => divisorPowerSum k n d + if d + 1 ∣ n then (d + 1) ^ k else 0

private theorem divisorPowerSum_eq (k n c : ℕ) :
    divisorPowerSum k n c = ∑ j ∈ Finset.range c, if j + 1 ∣ n then (j + 1) ^ k else 0 := by
  induction c with
  | zero => simp [divisorPowerSum]
  | succ c ih => rw [divisorPowerSum, ih, Finset.sum_range_succ]

theorem divisorPowerSum_self (k n : ℕ) :
    divisorPowerSum k n n = ArithmeticFunction.sigma k n := by
  rw [divisorPowerSum_eq, ArithmeticFunction.sigma_apply, Nat.divisors, Finset.sum_filter,
    Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

/-- Rational coefficient table given the Bernoulli number at the factor weight. -/
def principalTableWith (b : ℚ) (k t p : ℕ) : List ℚ :=
  (List.range p).map fun n ↦
    if k = 2 then
      if n = 0 then ((t : ℚ) - 1) / 24 else
        (divisorPowerSum 1 n n : ℚ) -
          if t ∣ n then (t : ℚ) * divisorPowerSum 1 (n / t) (n / t) else 0
    else if n = 0 then -b / (2 * k)
    else if t ∣ n then (divisorPowerSum (k - 1) (n / t) (n / t) : ℚ) else 0

/-- Rational coefficient table for a dilated conductor-one factor of even weight. -/
def principalTable (k t p : ℕ) : List ℚ :=
  principalTableWith (bernoulliTable (k + 1))[k]! k t p

theorem first_coeffs_principal (k t : ℕ+) (α β : DirichletCharacter ℂ 1)
    (he : Even (k : ℕ)) (p : ℕ) :
    first_coeffs p (productFactor k α β t) =
      (principalTable k t p).map (Rat.cast : ℚ → ℂ) := by
  rw [first_coeffs_eq_map_range, principalTable, principalTableWith, List.map_map]
  apply List.map_congr_left
  intro n _
  by_cases hk : (k : ℕ) = 2
  · obtain rfl : k = 2 := Subtype.ext hk
    rw [coeff_corrected_factor]
    by_cases hn : n = 0 <;> by_cases hd : (t : ℕ) ∣ n <;>
      simp [hn, hd, divisorPowerSum_self] <;> ring
  · have hp : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ) := by
      rw [modOne_apply, modOne_apply, one_mul, he.neg_one_pow]
    have h1 : (k : ℕ) ≠ 1 := by rintro h; rw [h] at he; exact (by decide : ¬ Even 1) he
    rw [qExpansion_productFactor_coeff k α β t (by simp [hk]) hp]
    by_cases hn : n = 0
    · subst n
      simp [hk, fourierCoeff, constantTerm, h1, generalizedBernoulli_modOne, eq_ratCast]
      simpa using bernoulli'_lookup (k : ℕ)
    · by_cases hd : (t : ℕ) ∣ n <;>
        simp [hk, hn, hd, fourierCoeff, twistedDivisorSum_modOne_eq_sigma, divisorPowerSum_self]

/-- Reuse one checked Bernoulli table across all factor weights of a basis. -/
theorem first_coeffs_principal_with_table (k t : ℕ+) (α β : DirichletCharacter ℂ 1)
    (he : Even (k : ℕ)) (p : ℕ) {n : ℕ} {bs : Array ℚ}
    (ht : bernoulliTable n = bs) (hk : (k : ℕ) < n) :
    first_coeffs p (productFactor k α β t) =
      (principalTableWith bs[(k : ℕ)]! k t p).map (Rat.cast : ℚ → ℂ) := by
  rw [first_coeffs_principal k t α β he, principalTable, ← ht,
    bernoulliTable_correct n k hk, bernoulli'_lookup]

/-- Finite rational convolution, with arrays for constant-time access at either end. -/
def ratProduct (p : ℕ) (xs ys : List ℚ) : List ℚ :=
  let a := xs.toArray
  let b := ys.toArray
  (List.range p).map fun n ↦
    ∑ i ∈ Finset.range (n + 1), a[i]?.getD 0 * b[n - i]?.getD 0

private theorem cast_read (xs : List ℚ) (i : ℕ) :
    (xs.map (Rat.cast : ℚ → ℂ))[i]?.getD 0 = (xs[i]?.getD 0 : ℚ) := by
  simp only [List.getElem?_map]
  cases xs[i]? <;> simp

theorem first_coeffs_rat_product (w p : ℕ) (f g : ℍ → ℂ) (xs ys : List ℚ)
    (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    (hx : first_coeffs p f = xs.map Rat.cast)
    (hy : first_coeffs p g = ys.map Rat.cast) :
    first_coeffs p (productColumn w 1 f g) = (ratProduct p xs ys).map Rat.cast := by
  rw [productColumn_one, first_coeffs_mul hf hg, hx, hy, productWindow, ratProduct, List.map_map]
  apply List.map_congr_left
  intro n _
  simp only [cauchyCoeff, Nat.zero_add, cast_read, Function.comp_apply]
  simp

/-- Write an entire rational table over one common denominator. -/
def scaledRats (d : ℕ) (xs : List ℤ) : List ℚ := xs.map (fun x ↦ mkRat x d)

/-- A single integer multiplication checks the full Cauchy product. -/
theorem first_coeffs_packed_column (w p : ℕ) (f g : ℍ → ℂ) (a b : ℕ) (xs ys zs : List ℤ)
    (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    (hx : first_coeffs p f = (scaledRats a xs).map Rat.cast)
    (hy : first_coeffs p g = (scaledRats b ys).map Rat.cast)
    (ha : a ≠ 0) (hb : b ≠ 0) (hl : zs.length = p)
    (hc : packedProductCheck p xs ys zs = true) :
    first_coeffs p (productColumn w 1 f g) = (scaledRats (a * b) zs).map Rat.cast := by
  rw [productColumn_one, first_coeffs_mul hf hg, hx, hy]
  have he (d : ℕ) : unpack d = (fun x : ℤ ↦ ((mkRat x d : ℚ) : ℂ)) := rfl
  simpa only [scaledRats, List.map_map, Function.comp_def, he] using
    productWindow_packed ha hb hl (packedProductCheck_sound hc)

theorem analytic_cons_column (s : ℂ) (f : ℍ → ℂ) (ts : List (ℂ × (ℍ → ℂ)))
    (hf : AnalyticAtInfty f) (ht : AnalyticAtInfty (productCombination ts)) :
    AnalyticAtInfty (productCombination ((s, f) :: ts)) := by
  have hs : AnalyticAtInfty (s • f) := by
    unfold AnalyticAtInfty
    rw [cuspFunction_smul hf.continuousAt]
    exact analyticAt_const.smul hf
  change AnalyticAt ℂ (cuspFunction 1 (s • f + productCombination ts)) 0
  rw [cuspFunction_add hs.continuousAt ht.continuousAt]
  exact hs.add ht

theorem analytic_nil_column : AnalyticAtInfty (productCombination []) :=
  analyticAt_cuspFunction_productCombination [] (by simp)

theorem cyclotomicValue_singleton (b : ℕ) [NeZero b] (x : ℚ) :
    cyclotomicValue b [x] = (x : ℂ) := by simp [cyclotomicValue]

/-- A scaled first column and the remaining columns are combined in the same order as PARI. -/
def addColumn (a : ℚ) (xs ys : List ℚ) : List ℚ :=
  List.zipWith (fun x y ↦ a * x + y) xs ys

theorem first_coeffs_cons_column (p : ℕ) (s : ℂ) (a : ℚ) (hs : s = a) (f : ℍ → ℂ)
    (ts : List (ℂ × (ℍ → ℂ))) (xs ys : List ℚ)
    (hf : AnalyticAtInfty f) (ht : AnalyticAtInfty (productCombination ts))
    (hx : first_coeffs p f = xs.map Rat.cast)
    (hy : first_coeffs p (productCombination ts) = ys.map Rat.cast) :
    first_coeffs p (productCombination ((s, f) :: ts)) =
      (addColumn a xs ys).map Rat.cast := by
  subst s
  have lx := congrArg List.length hx
  have ly := congrArg List.length hy
  simp only [first_coeffs_length, List.length_map] at lx ly
  apply List.ext_getElem
  · simp [addColumn, ← lx, ← ly]
  · intro i hi hi'
    have hp : i < p := by simpa using hi
    rw [first_coeffs_getElem p _ i hi]
    change (qExpansion 1 ((a : ℂ) • f + productCombination ts)).coeff i = _
    have hs : AnalyticAtInfty ((a : ℂ) • f) := by
      unfold AnalyticAtInfty
      rw [cuspFunction_smul hf.continuousAt]
      exact analyticAt_const.smul hf
    rw [UpperHalfPlane.qExpansion_add hs ht, UpperHalfPlane.qExpansion_smul hf,
      map_add, PowerSeries.coeff_smul, smul_eq_mul, coeff_of_prefix hx i hp, coeff_of_prefix hy i hp]
    simp [addColumn]

theorem first_coeffs_nil_column (p : ℕ) :
    first_coeffs p (productCombination []) = (List.replicate p (0 : ℚ)).map Rat.cast := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [first_coeffs_getElem p _ i hi]
    simp [productCombination, UpperHalfPlane.qExpansion_zero]

theorem replace_rat_prefix {f : ℍ → ℂ} {p : ℕ} {xs ys : List ℚ}
    (h : first_coeffs p f = xs.map Rat.cast) (hc : xs = ys) :
    first_coeffs p f = ys.map Rat.cast := hc ▸ h

/-- Keep the executable rational series in a prefix lemma. The proof identifies the
entire window with the form, so a literal query can use a shorter verified evaluation. -/
def rationalWindow {p : ℕ} (f : ℍ → ℂ) (xs : List ℚ)
    (_ : first_coeffs p f = xs.map Rat.cast) : List ℂ := xs.map Rat.cast

theorem rationalWindow_entry {p : ℕ} {f : ℍ → ℂ} {xs : List ℚ}
    (h : first_coeffs p f = xs.map Rat.cast) (n : ℕ) (hn : n < p) {v : ℂ}
    (entry : (qExpansion 1 f).coeff n = v) :
    (rationalWindow f xs h)[n]'(by simpa [rationalWindow, ← h] using hn) = v :=
  (coeff_of_prefix h n hn).symm.trans entry

end WeightTwoCusps.Eisenstein.Tactic
