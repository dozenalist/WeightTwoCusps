module

public import Eisenstein.ProductBasisForm
public meta import Lean.Elab.Term

/-! # Exact cyclotomic literals for large PARI coordinates

Each literal stores integer coefficients of an ascending power-basis polynomial and
one positive common denominator. The elaborator checks the decimal input and emits
ordinary Lean integer and natural number literals in the resulting expression.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

def cyclotomicQuotient (m : ℕ) [NeZero m] (nums : List ℤ) (den : ℕ) : ℂ :=
  cyclotomicValue m (nums.map fun (a : ℤ) ↦ (a : ℚ) / den)

end WeightTwoCusps.Eisenstein

end

public meta section
open Lean Elab Term Meta

/-- `cyclotomic% 6 "7 -35 / 9"` represents `(7 - 35 ζ₆)/9`. -/
elab "cyclotomic% " m:num s:str : term => do
  let [numerator, denominator] := s.getString.splitOn " / "
    | throwErrorAt s "expected integer coefficients followed by ' / ' and a denominator"
  let some den := denominator.toNat?
    | throwErrorAt s "expected a natural denominator"
  if den == 0 || m.getNat == 0 then
    throwErrorAt s "the cyclotomic order and denominator must be positive"
  let nums ← (numerator.splitOn " ").mapM fun word ↦ do
    let some a := word.toInt? | throwErrorAt s "invalid integer coefficient {word}"
    return a
  mkAppM ``WeightTwoCusps.Eisenstein.cyclotomicQuotient
    #[toExpr m.getNat, toExpr nums, toExpr den]
