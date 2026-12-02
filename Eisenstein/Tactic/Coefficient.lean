module

public import Eisenstein.ModularForm
public import Eisenstein.ProductBasisForm
public import Eisenstein.Tactic.Evaluation
public import Eisenstein.Tactic.PrefixCache
public import Eisenstein.Tactic.ProductEvaluation
public meta import Mathlib.Tactic.NormNum

/-! # The `eisenstein_coeff` tactic -/

public meta section

open WeightTwoCusps UpperHalfPlane DirichletCharacter TauCeti.EisensteinSeries
open Lean.Parser.Tactic

namespace WeightTwoCusps.Eisenstein.Tactic

/-- Evaluate a coefficient or a `first_coeffs` list, including products.
Use `using h` to read a certified answer, `using ha, hb` to supply factor tables,
and `extending h` to compute the next terms of a certified prefix. -/
syntax (name := eisensteinCoeff) "eisenstein_coeff"
  (" [" ((simpStar <|> simpErase <|> simpLemma),*,?) "]")? : tactic
syntax (name := eisensteinCoeffUsing) "eisenstein_coeff" " using " term : tactic
syntax (name := eisensteinCoeffFactors) "eisenstein_coeff" " using " term:arg "," term:arg
  (" [" ((simpStar <|> simpErase <|> simpLemma),*,?) "]")? : tactic
syntax (name := eisensteinCoeffExtending) "eisenstein_coeff" " extending " term:arg
  (" [" ((simpStar <|> simpErase <|> simpLemma),*,?) "]")? : tactic

syntax "eisenstein_analytic" : tactic
macro_rules
  | `(tactic| eisenstein_analytic) => `(tactic| first
  | assumption
  | exact analyticAtInfty_E2
  | exact analyticAt_cuspFunction_series ..
  | exact analyticAtInfty_ofCharacter ..
  | exact analyticAtInfty_eisensteinSeries ..
  | exact analyticAt_cuspFunction_productFactor ..
  | (apply ModularFormClass.analyticAt_cuspFunction_zero _ one_pos
     first | assumption | exact one_mem_strictPeriods_SL
           | exact TauCeti.one_mem_strictPeriods_Gamma0_map _
           | exact TauCeti.one_mem_strictPeriods_Gamma1_map _)
  | (apply analyticAtInfty_mul <;> eisenstein_analytic))

macro_rules
  | `(tactic| eisenstein_coeff using $a, $b) =>
    `(tactic| eisenstein_coeff using $a, $b [])
  | `(tactic| eisenstein_coeff using $a, $b [$facts,*]) =>
    `(tactic| (have factorLeft : first_coeffs _ _ = _ := $a
               have factorRight : first_coeffs _ _ = _ := $b
               eisenstein_coeff [append_from_prefix factorLeft, append_from_prefix factorRight,
                 prefix_of_prefix factorLeft, prefix_of_prefix factorRight,
                 factorLeft, factorRight, $facts,*]))
  | `(tactic| eisenstein_coeff extending $h) => `(tactic| eisenstein_coeff extending $h [])
  | `(tactic| eisenstein_coeff extending $h [$facts,*]) =>
    `(tactic| (apply extend_prefix $h (by decide) (by rfl)
               try simp only [List.drop_succ_cons, List.drop_zero, Nat.reduceSub]
               all_goals eisenstein_coeff [$facts,*]))
  | `(tactic| eisenstein_coeff using $h) =>
    `(tactic| first
      | exact prefix_of_prefix $h _ (by decide)
      | exact (coeff_of_prefix $h _ (by decide)).trans (by norm_num))
  | `(tactic| eisenstein_coeff) => `(tactic| eisenstein_coeff [])
  | `(tactic| eisenstein_coeff [$facts,*]) =>
    `(tactic| set_option backward.isDefEq.respectTransparency false in (
      classical
      try simp (disch := first | eisenstein_analytic | decide) only
        [↓ cachedPrefix, ↓ cachedCoefficient, ↓ map_coeffs_mul, ModularForm.coe_mul,
         ModularForm.coe_pow, fun_mul_apply, fun_square_apply, fun_square, productColumn_one,
         first_coeffs_mul, coeff_mul_window, Nat.reduceAdd, Nat.reduceSub, $facts,*]
      all_goals try (simp only [productWindow_numeric, List.headD_cons, List.headD_nil] <;> rfl)
      try simp (disch := first
        | assumption
        | rfl
        | exact isPrimitive_one_level_one
        | decide
        | norm_num [modOne_apply, $facts,*]) only
        [first_coeffs_eq_map_range, coefficientRange, List.map_cons, List.map_nil,
        qExpansion_eisensteinSeries_coeff, qExpansion_ofCharacter_coeff,
        qExpansion_series_coeff, qExpansion_modularForm_coeff,
        qExpansion_complementaryCharacterForm_coeff, qExpansion_raised_coeff_nat,
        qExpansion_normalized_coeff,
        qExpansion_E2_coeff, qExpansion_coeff_correctedE2,
        qExpansion_productFactor_corrected, PowerSeries.coeff_smul, smul_eq_mul,
        qExpansion_productFactor_coeff,
        qExpansion_E₄_coeff, qExpansion_E₆_coeff,
        _root_.EisensteinSeries.E_qExpansion_coeff,
        fourierCoeff, PNat.val_ofNat, PNat.mk_coe, cast_sigma, Nat.div_one, one_dvd,
        Nat.reduceAdd, Nat.reduceDiv, Nat.reduceSub, Nat.reduceEqDiff, ite_true, ite_false,
        twistedDivisorSum_ofNat, primePowerFactor_one, modOne_apply, principal_apply_nat,
        ZMod.val_natCast, ZMod.val_ofNat, $facts,*]
      all_goals norm_num [constantTerm, twistedDivisorSum_ofNat,
        primePowerFactor, primePowerFactor_one,
        modOne_apply, principal_apply_nat, MulChar.ringHomComp_apply, Finset.sum_range_succ,
        generalizedBernoulli_range, generalizedBernoulli_modOne, cast_sigma,
        -twistedDivisorSum_modOne_eq_sigma,
        Polynomial.bernoulli, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
        bernoulli, bernoulli'_ofNat, eq_ratCast, $facts,*]
      all_goals try simp (disch := first | rfl | assumption) only
        [principal_apply_residue, ZMod.val_natCast, ZMod.val_ofNat, $facts,*]
      all_goals try simp only [productWindow_numeric, List.headD_cons, List.headD_nil]
      all_goals try (simp only [productWindow, cauchyCoeff, coefficientRange,
        List.map_cons, List.map_nil, Finset.sum_range_succ, Finset.sum_range_zero,
        Nat.reduceAdd, Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Option.getD_none, List.headD_cons, List.headD_nil]
        <;> norm_num [Complex.I_mul_I, $facts,*])
      all_goals first | rfl | assumption | (norm_num <;> (repeat' apply And.intro) <;> ring)
      done))

end WeightTwoCusps.Eisenstein.Tactic
