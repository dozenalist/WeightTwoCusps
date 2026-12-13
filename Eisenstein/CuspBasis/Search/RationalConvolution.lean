module

public import Eisenstein.CuspBasis.Search.IntegerRows
public import Eisenstein.CuspBasis.Search.SharedTables
public import Eisenstein.Tactic.Product
import all Eisenstein.CuspBasis.Search.Fourier
import all Init.Data.Nat.Fold

/-! A single packed multiplication certifies a whole rational product window. -/

@[expose] public section
open WeightTwoCusps.EtaQuotient
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The constant is the only possible denominator in a full-level Eisenstein factor. -/
def principalCoefficients (c : ℚ) (xs : List ℕ) : Column :=
  (singleRat c :: xs.map natPoly).toArray

def principalChannel (c : ℚ) (xs : List ℕ) : IntegerChannel :=
  ⟨(c.num :: xs.map (fun n => ((n * c.den : ℕ) : ℤ))).toArray, c.den⟩

private theorem scalar_head (n : ℕ) : (natPoly n).head?.getD 0 = (n : ℚ) := by
  by_cases h : n = 0 <;> simp [natPoly, h]

private theorem principalWidth (xs : List ℕ) :
    (xs.map natPoly).foldl (fun w p => max w p.length) 1 = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have h : max 1 (natPoly x).length = 1 := by by_cases h : x = 0 <;> simp [natPoly, h]
    rw [h, ih]

theorem preparePrincipal (c : ℚ) (hc : c ≠ 0) (xs : List ℕ) :
    prepareFactor (principalCoefficients c xs) = [principalChannel c xs] := by
  have width : scalarWidth (principalCoefficients c xs) = 1 := by
    simpa [scalarWidth, principalCoefficients, singleRat, hc] using principalWidth xs
  have den : scalarDenominator (principalCoefficients c xs) = c.den := by
    simp [scalarDenominator, principalCoefficients, singleRat, hc, List.foldl_map, scalar_head]
  rw [prepareScalarChannel _ _ width den]
  simp [scalarChannel, principalChannel, principalCoefficients, singleRat, hc,
    List.map_map, Function.comp_def, scalar_head]

private theorem channelDiagonal_eq (a b : IntegerChannel) (n : ℕ) :
    channelDiagonal a b n = mkRat
      (convolution (tableCoefficient a.numerators.toList) (tableCoefficient b.numerators.toList) n)
      (a.denominator * b.denominator) := by
  unfold channelDiagonal convolution
  apply congrArg (mkRat · _)
  have get (v : Array ℤ) (i : ℕ) : tableCoefficient v.toList i = v[i]! := by
    by_cases h : i < v.size <;> simp [tableCoefficient, h, getElem!_pos, getElem?_pos]
  simp only [get]
  generalize n + 1 = count
  induction count with
  | zero => simp
  | succ count ih => rw [Nat.fold_succ, Finset.sum_range_succ, ih]

private theorem productDiagonal_one (a b : IntegerChannel) (n : ℕ) :
    productDiagonal (.ofOrder 1) [a] [b] n = singleRat (channelDiagonal a b n) := by
  have len : (ValueField.ofOrder 1).lower.length = 1 := rfl
  simp [productDiagonal, integralDiagonal, Poly.add, Poly.reduce, Poly.trim, len, singleRat]

private theorem ordinary_reference (c : Product) (p : ℕ) :
    columnReference fullLevelContext ⟨1, c⟩ p 1 =
      heckeWindow ⟨1, c⟩ p 1 (productDiagonal (.ofOrder 1)
        (prepareFactor (factorReference fullLevelContext c.left p))
        (prepareFactor (factorReference fullLevelContext c.right p))) := by
  simp [columnReference, fullLevelContext]
  rfl

theorem rationalProduct_checked (c : Product) (p : ℕ) (a b : IntegerChannel)
    (ha : [a] = prepareFactor (factorReference fullLevelContext c.left p))
    (hb : [b] = prepareFactor (factorReference fullLevelContext c.right p))
    (zs : List ℤ) (hz : zs.length = p + 1)
    (ok : Tactic.packedProductCheck (p + 1) a.numerators.toList b.numerators.toList zs = true) :
    (integerRow (a.denominator * b.denominator) zs).toArray =
      columnReference fullLevelContext ⟨1, c⟩ p 1 := by
  simp only [ordinary_reference, ← ha, ← hb, heckeWindow, indexWindow_eq]
  apply Array.ext
  · simp [integerRow, hz]
  · intro i _ hj
    have hi : i < p + 1 := by simpa using hj
    have hin : i < zs.length := by rwa [hz]
    have coeff := Tactic.packedProductCheck_sound ok ⟨i, hi⟩
    simpa [integerRow, Array.getElem_range, heckeCoeff, productDiagonal_one, channelDiagonal_eq,
      tableCoefficient, hin] using congrArg (fun z => singleRat (mkRat z
        (a.denominator * b.denominator))) coeff.symm

/-- For ordinary full-level products the requested column is exactly the window of
the Cauchy product. Check the integer numerators together, then use the factor denominators. -/
def rationalProductColumn (c : Product) (p : ℕ) (a b : IntegerChannel)
    (ha : [a] = prepareFactor (factorReference fullLevelContext c.left p))
    (hb : [b] = prepareFactor (factorReference fullLevelContext c.right p))
    (zs : List ℤ) (hz : zs.length = p + 1)
    (ok : Tactic.packedProductCheck (p + 1) a.numerators.toList b.numerators.toList zs = true) :
    {v // v = columnReference fullLevelContext ⟨1, c⟩ p 1} :=
  ⟨_, rationalProduct_checked c p a b ha hb zs hz ok⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
