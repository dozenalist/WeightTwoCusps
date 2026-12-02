module

public import Eisenstein.ProductBasisForm
public import Eisenstein.Tactic.Evaluation
public meta import Mathlib.Tactic.NormNum
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # Fourier coefficients of concrete Eisenstein product expressions -/

public section

namespace WeightTwoCusps.Eisenstein

open UpperHalfPlane

/-- Coefficient extraction through the normalization scalar of the exceptional
weight-two factor, before reducing its positive-natural dilation. -/
theorem coeff_corrected_factor (α β : DirichletCharacter ℂ 1) (t : ℕ+) (n : ℕ) :
    (qExpansion 1 (productFactor 2 α β t)).coeff n =
      (-1 / 24 : ℂ) * (if n = 0 then (1 : ℂ) - (t : ℕ) else
        -24 * ((ArithmeticFunction.sigma 1 n : ℂ) -
          if (t : ℕ) ∣ n then (t : ℕ) * (ArithmeticFunction.sigma 1 (n / t) : ℂ) else 0)) := by
  rw [qExpansion_productFactor_corrected, PowerSeries.coeff_smul, smul_eq_mul,
    TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2]

theorem analyticAt_productColumn_factors {u v r s : ℕ}
    [NeZero u] [NeZero v] [NeZero r] [NeZero s] (weight : ℕ) (k l t d : ℕ+)
    (α : DirichletCharacter ℂ u) (β : DirichletCharacter ℂ v)
    (γ : DirichletCharacter ℂ r) (δ : DirichletCharacter ℂ s) :
    AnalyticAt ℂ (cuspFunction 1 (productColumn weight 1
      (productFactor k α β t) (productFactor l γ δ d))) 0 :=
  analyticAt_cuspFunction_productColumn_one weight (analyticAt_cuspFunction_productFactor ..)
    (analyticAt_cuspFunction_productFactor ..)

theorem coeff_productColumn_factors {u v r s : ℕ}
    [NeZero u] [NeZero v] [NeZero r] [NeZero s] (weight n : ℕ) (k l t d : ℕ+)
    (α : DirichletCharacter ℂ u) (β : DirichletCharacter ℂ v)
    (γ : DirichletCharacter ℂ r) (δ : DirichletCharacter ℂ s) :
    (qExpansion 1 (productColumn weight 1 (productFactor k α β t)
      (productFactor l γ δ d))).coeff n =
      ∑ i ∈ Finset.range (n + 1), (qExpansion 1 (productFactor k α β t)).coeff i *
        (qExpansion 1 (productFactor l γ δ d)).coeff (n - i) :=
  qExpansion_productColumn_one_coeff weight n (analyticAt_cuspFunction_productFactor ..)
    (analyticAt_cuspFunction_productFactor ..)

theorem stdAddChar_primitive (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod m)) m := by
  have h := ZMod.stdAddChar_coe (N := m) 1
  simp only [Int.cast_one, mul_one] at h
  rw [h]
  exact Complex.isPrimitiveRoot_exp m (NeZero.ne _)

theorem stdAddChar_two : ZMod.stdAddChar (1 : ZMod 2) = -1 :=
  (stdAddChar_primitive 2).eq_neg_one_of_two_right

theorem stdAddChar_six_relation :
    ZMod.stdAddChar (1 : ZMod 6) ^ 2 - ZMod.stdAddChar (1 : ZMod 6) + 1 = 0 := by
  have h := (stdAddChar_primitive 6).isRoot_cyclotomic (by decide : 0 < 6)
  simpa [Polynomial.IsRoot, Polynomial.cyclotomic_six] using h

end WeightTwoCusps.Eisenstein

public meta section

open Lean.Parser.Tactic UpperHalfPlane DirichletCharacter TauCeti.EisensteinSeries
open WeightTwoCusps.Eisenstein

namespace WeightTwoCusps.Eisenstein.Tactic

macro "eisenstein_product_members" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, analyticAt_productColumn_factors]
  done))

/-- Expand a finite combination, take the convolution of each ordinary product and
evaluate its Eisenstein factors. Supply definitions of forms, products, characters
and their exponents as simp lemmas, along with their values at `-1`. -/
syntax "eisenstein_product_coeff" (" [" ((simpStar <|> simpErase <|> simpLemma),*,?) "]")? : tactic
syntax "eisenstein_product_coeff" " [" ((simpStar <|> simpErase <|> simpLemma),*,?) "]"
  " parity " "[" ((simpStar <|> simpErase <|> simpLemma),*,?) "]" : tactic

macro_rules
  | `(tactic| eisenstein_product_coeff) => `(tactic| eisenstein_product_coeff [])
  | `(tactic| eisenstein_product_coeff [$facts,*]) =>
    `(tactic| eisenstein_product_coeff [$facts,*] parity [$facts,*])
  | `(tactic| eisenstein_product_coeff [$facts,*] parity [$signs,*]) => `(tactic| (
    classical
    try simp only [$facts,*]
    try simp (disch := eisenstein_product_members)
      only [qExpansion_productCombination, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, map_add, PowerSeries.coeff_smul,
        map_zero, smul_eq_mul]
    try simp only [coeff_productColumn_factors,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    try simp (disch := first |
      (simp only [modOne_apply, $signs,*] <;> norm_num <;> done) | decide) only
      [coeff_corrected_factor, qExpansion_productFactor_coeff]
    try simp only [qExpansion_coeff_correctedE2, fourierCoeff, PNat.val_ofNat,
      PNat.mk_coe, cast_sigma, Nat.div_one, one_dvd, Nat.reduceAdd, Nat.reduceDiv,
      Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false, twistedDivisorSum_ofNat,
      primePowerFactor_one, modOne_apply, principal_apply_nat, ZMod.val_natCast,
      ZMod.val_ofNat, $facts,*]
    all_goals norm_num [constantTerm, twistedDivisorSum_ofNat, primePowerFactor,
      primePowerFactor_one, modOne_apply, principal_apply_nat, Finset.sum_range_succ,
      generalizedBernoulli_range, generalizedBernoulli_modOne, cast_sigma,
      -twistedDivisorSum_modOne_eq_sigma, Polynomial.bernoulli, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, bernoulli, bernoulli'_ofNat, eq_ratCast,
      characterOfExponents_apply_table, cyclotomicValue, List.foldr, List.getD,
      stdAddChar_two, $facts,*]
    all_goals first | (norm_num <;> ring <;> done) |
      (have hζ := stdAddChar_six_relation; grind)))

end WeightTwoCusps.Eisenstein.Tactic
