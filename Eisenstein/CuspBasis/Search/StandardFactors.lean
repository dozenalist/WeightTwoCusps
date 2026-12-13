module

public import Eisenstein.CuspBasis.Search.RationalConvolution
meta import Eisenstein.CuspBasis.Search.RationalConvolution
meta import Lean.Elab.Tactic

/-! The first 100 coefficients of a standard Eisenstein factor in integer coordinates. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

def sigmaPowers (w : ℕ) (ds : List (List ℕ)) :=
  ds.map fun d => (d.map (· ^ (w - 1))).sum

private theorem scalar_constant (b w : ℚ) :
    Poly.trim (Poly.reduce (ValueField.ofOrder 1).lower
      (Poly.scale (-1 / (2 * w)) (Poly.scale b [1]))) = singleRat (-1 / (2 * w) * b) := by
  generalize -1 / (2 * w) = a
  have len : (ValueField.ofOrder 1).lower.length = 1 := rfl
  by_cases hb : b = 0 <;> by_cases ha : a = 0 <;>
    simp [Poly.scale, Poly.trim, Poly.reduce, singleRat, hb, ha, len]

private theorem tableValues_scalars (b : ℚ) (w : ℕ) (d : List ℕ) (ds : List (List ℕ)) :
    tableValues b w (d :: ds).toArray =
      principalCoefficients (-1 / (2 * (w : ℚ)) * b) (sigmaPowers w ds) := by
  simp only [tableValues, principalCoefficients, sigmaPowers, List.size_toArray,
    List.length_cons, List.range_succ_eq_map, List.zipWith_cons_cons, scalar_constant,
    List.zipWith_map_left]
  apply congrArg List.toArray
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem_zipWith]

def standardConstant (bern : BernoulliReader) (w : ℕ) := -1 / (2 * (w : ℚ)) * (bern w).val

def standardChannel (bern : BernoulliReader) (w : ℕ) :=
  principalChannel (standardConstant bern w) (sigmaPowers w prefixDivisors.toList.tail)

theorem standardChannel_ok (bern : BernoulliReader) (w : ℕ) (hw : 2 < w)
    (hc : standardConstant bern w ≠ 0) :
    [standardChannel bern w] = prepareFactor (factorReference fullLevelContext
      (principalFactor w) 99) := by
  let f := factorFromTable bern w 99 prefixDivisors prefixDivisors_ok hw
  rw [← f.property]
  change _ = prepareFactor (tableValues (bern w).val w prefixDivisors)
  have h : prefixDivisors = ([] :: prefixDivisors.toList.tail).toArray := rfl
  conv_rhs => rw [h, tableValues_scalars]
  exact (preparePrincipal _ hc _).symm

def standardChannels (count : ℕ) :=
  ((List.range count).map (standardChannel sharedBernoulli)).toArray

open Lean Meta Elab Tactic in
/-- The standard factor table covers the same 64 indices as the Bernoulli table.
It contains the factors alone, independently of the search and its target weight. -/
noncomputable def smallStandardChannels : Array IntegerChannel := by
  run_tac
    let entries := (standardChannels 64).toList.map fun a =>
      mkApp2 (mkConst ``IntegerChannel.mk) (toExpr a.numerators) (toExpr a.denominator)
    (← getMainGoal).assign (← mkArrayLit (mkConst ``IntegerChannel) entries)

open Lean Meta Elab Tactic in
theorem smallStandardChannels_ok : standardChannels 64 = smallStandardChannels := by
  run_tac (← getMainGoal).assign (← mkEqRefl (mkConst ``smallStandardChannels))

noncomputable def savedChannel (w : ℕ) :=
  smallStandardChannels[w]?.getD (standardChannel sharedBernoulli w)

theorem savedChannel_eq (w : ℕ) : savedChannel w = standardChannel sharedBernoulli w := by
  unfold savedChannel
  rw [← smallStandardChannels_ok]
  by_cases hw : w < 64 <;> simp [standardChannels, hw]

noncomputable def savedPrepared (w : ℕ) (hw : 2 < w) (hc : standardConstant sharedBernoulli w ≠ 0) :
    {xs // xs = prepareFactor (factorReference fullLevelContext (principalFactor w) 99)} :=
  ⟨[savedChannel w], by rw [savedChannel_eq]; exact standardChannel_ok _ _ hw hc⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
