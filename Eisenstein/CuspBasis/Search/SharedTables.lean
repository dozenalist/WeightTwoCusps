module

public import Eisenstein.CuspBasis.Search.LevelOne
import all Eisenstein.CuspBasis.Search.LevelOne
meta import Eisenstein.CuspBasis.Search.LevelOne
meta import Mathlib.Util.Qq
meta import Lean.Elab.Tactic

/-! Rational constants and divisor lists shared across full-level declarations. -/

open Lean Meta Elab Tactic Qq Mathlib.Meta.NormNum
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Positive-convention Bernoulli numbers of indices zero through 63.
Their triangular recurrence is checked once when this module is built. -/
@[expose] public def smallBernoullis : Array ℚ := by
  run_tac
    let values := WeightTwoCusps.Eisenstein.Tactic.bernoulliTable 64
    (← getMainGoal).assign (← mkArrayLit q(ℚ) (values.toList.map mkRawRatLit))

public theorem smallBernoullis_ok : bernoulliCheck smallBernoullis = true := by decide +kernel

@[expose] public def sharedBernoulli := verifiedBernoulli smallBernoullis smallBernoullis_ok

/-- Divisors for the standard 100-coefficient prefix, independent of the weight. -/
@[expose] public def prefixDivisors : Array (List ℕ) := by
  run_tac (← getMainGoal).assign (toExpr (divisorTable 99))

public theorem prefixDivisors_ok : divisorTable 99 = prefixDivisors := by
  run_tac (← getMainGoal).assign (← mkEqRefl (mkConst ``prefixDivisors))

@[expose] public def sharedDivisors := tableDivisors 99 prefixDivisors prefixDivisors_ok

@[expose] public def diagonalSum (a b : IntegerChannel) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => diagonalSum a b n i + a.numerators[i]! * b.numerators[n-i]!

private theorem diagonalSum_eq (a b : IntegerChannel) (n i : ℕ) :
    diagonalSum a b n i = i.fold (fun j _ s => s + a.numerators[j]! * b.numerators[n-j]!) 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [diagonalSum, Nat.fold_succ, ih]

@[expose] public def shortDiagonal (as bs : List IntegerChannel) (n : ℕ) : Poly :=
  match as, bs with
  | [a], [b] =>
    let q := mkRat (diagonalSum a b n (n+1)) (a.denominator * b.denominator)
    Poly.trim (Poly.reduce (ValueField.ofOrder 1).lower (Poly.add [q] [0]))
  | _, _ => productDiagonal (.ofOrder 1) as bs n

private theorem shortDiagonal_eq (as bs : List IntegerChannel) :
    shortDiagonal as bs = productDiagonal (.ofOrder 1) as bs := by
  funext n
  unfold shortDiagonal
  split
  · rw [diagonalSum_eq]; rfl
  · rfl

/-- The short Hecke windows use a structural dot product. -/
@[expose] public def shortColumn (bern : BernoulliReader) (c : ProductColumn) (last q : ℕ) :
    {v // v = columnReference (.ofOrder 1 levelOneTables) c last q} :=
  let p := q * c.prime * last
  let a := levelOneFactor bern c.factors.left p
  let b := levelOneFactor bern c.factors.right p
  ⟨heckeWindow c last q (shortDiagonal (prepareFactor a.val) (prepareFactor b.val)), by
    rw [shortDiagonal_eq, a.property, b.property]; rfl⟩

/-- Traverse the divisor lists along with the degrees. Every list is consumed once. -/
@[expose] public def tableValues (b : ℚ) (w : ℕ) (ds : Array (List ℕ)) : Column :=
  let c := Poly.scale (-1 / (2 * w)) (Poly.scale b [1])
  ((List.range ds.size).zipWith (fun n (divs : List ℕ) =>
    if n = 0 then Poly.trim (Poly.reduce (ValueField.ofOrder 1).lower c)
    else natPoly ((divs.map (· ^ (w-1))).sum)) ds.toList).toArray

private theorem tableValues_eq (b : ℚ) (w p : ℕ) :
    tableValues b w (divisorTable p) =
      principalValues (fun _ => ⟨_, rfl⟩) b w p := by
  apply Array.ext <;> simp [tableValues, principalValues, divisorTable, indexWindow]

@[expose] public def factorFromTable (bern : BernoulliReader) (w p : ℕ)
    (ds : Array (List ℕ)) (ok : divisorTable p = ds) (hw : 2 < w) :
    {v // v = factorReference (.ofOrder 1 levelOneTables) (principalFactor w) p} :=
  ⟨tableValues (bern w).val w ds, by
    rw [← ok, tableValues_eq]
    simpa [levelOneFactorWith, principalFactor, hw] using
      (levelOneFactorWith (fun _ => ⟨_, rfl⟩) bern (principalFactor w) p).property⟩

@[expose] public def scalarWidth (v : Column) :=
  v.toList.foldl (fun w p => max w p.length) 0

@[expose] public def scalarDenominator (v : Column) :=
  (v.toList.map (·.headD 0)).foldl (fun d q => d.lcm q.den) 1

/-- Use the checked common denominator once for an entire rational channel. -/
@[expose] public def scalarChannel (v : Column) (d : ℕ) : List IntegerChannel :=
  [⟨(v.toList.map fun p => let q := p.headD 0; q.num * ((d / q.den : ℕ) : ℤ)).toArray, d⟩]

public theorem prepareScalarChannel (v : Column) (d : ℕ) (w : scalarWidth v = 1)
    (hd : scalarDenominator v = d) : prepareFactor v = scalarChannel v d := by
  have width : v.foldl (fun w p => max w p.length) 0 = 1 := by simpa [scalarWidth] using w
  have den : (v.map (·.headD 0)).foldl (fun s q => s.lcm q.den) 1 = d := by
    rwa [← Array.foldl_toList, Array.toList_map]
  rw [prepareFactor, width]
  simp only [integerChannels, IntegerChannel.ofArray, den, scalarChannel]
  simp only [Int.natCast_ediv, List.headD_eq_head?_getD, Array.map_map, List.cons.injEq,
    IntegerChannel.mk.injEq, and_true]
  apply Array.toList_inj.mp
  simp

end WeightTwoCusps.Eisenstein.CuspBasis.Search
