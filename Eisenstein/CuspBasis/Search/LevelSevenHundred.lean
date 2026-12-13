module

public import Eisenstein.CuspBasis.Search.LevelSevenFactors
public import Eisenstein.CuspBasis.Search.LevelSevenWindow
import all Eisenstein.CuspBasis.Search.LevelSevenWindow

/-! An on-demand convolution evaluator for the 100-term cubic Fourier window. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour

/-- Structural evaluation of the integer Cauchy sum across module boundaries.
The executable's `channelDiagonal` uses `Nat.fold`, whose body is private. -/
def integerSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => integerSum f k + f k

private theorem integerSum_eq (f : ℕ → ℤ) (k : ℕ) :
    integerSum f k = k.fold (fun i _ s => s + f i) 0 := by
  induction k with
  | zero => simp [integerSum]
  | succ k ih => rw [integerSum, Nat.fold_succ, ih]

def diagonal (a b : IntegerChannel) (n : ℕ) : ℚ :=
  mkRat (integerSum (fun i => a.numerators[i]! * b.numerators[n-i]!) (n+1))
    (a.denominator * b.denominator)

private theorem diagonal_eq (a b : IntegerChannel) (n : ℕ) :
    diagonal a b n = channelDiagonal a b n := by
  simp only [diagonal, channelDiagonal, integerSum_eq]

def integralProduct (right : List IntegerChannel) (n : ℕ) : List IntegerChannel → Poly
  | [] => []
  | a :: as => Poly.add (right.map (diagonal a · n)) (0 :: integralProduct right n as)

private theorem integralProduct_eq (right : List IntegerChannel) (n : ℕ)
    (left : List IntegerChannel) :
    integralProduct right n left = integralDiagonal right n left := by
  induction left with
  | nil => rfl
  | cons a as ih => simp only [integralProduct, integralDiagonal, diagonal_eq, ih]

def productCoefficient (a b : List IntegerChannel) (n : ℕ) : Poly :=
  Poly.trim (Poly.reduce [-1,1] (integralProduct b n a))

private theorem productCoefficient_eq (a b : List IntegerChannel) :
    productCoefficient a b = productDiagonal (.ofOrder 6) a b := by
  funext n
  rw [productCoefficient, integralProduct_eq]
  rfl

/-- The first and third product columns have nonzero coordinates. Reading
one position computes the corresponding two Cauchy diagonals. -/
def hundredPolynomials (fs : Array (List IntegerChannel)) : List Poly :=
  let product (c : ProductColumn) (a b : ℕ) :=
    (heckeWindow c 99 1 (productCoefficient fs[a]! fs[b]!)).toList
  (sumListRow (.ofOrder 6) [product p1 0 1, [], product p5 2 2]
    100 [(1,[4]),(3,[-8,3])]).take 100

private theorem ignoreMiddle (a b c : List Poly) :
    sumListRow (.ofOrder 6) [a,b,c] 100 [(1,[4]),(3,[-8,3])] =
      sumListRow (.ofOrder 6) [a,[],c] 100 [(1,[4]),(3,[-8,3])] := rfl

set_option maxRecDepth 16384 in
private theorem referencePolynomials_hundred :
    referencePolynomials 99 = hundredPolynomials savedFactors := by
  unfold referencePolynomials windows
  rw [ignoreMiddle, ← preparedFactors_eq_saved]
  simp only [hundredPolynomials, productCoefficient_eq]
  rfl

/-- The saved data consists only of individual factors. The row and its
coordinates are exactly those selected by the search. -/
theorem selectedPrefix_eq_hundred {mode prefer : Bool}
    (run : basis 7 4 2 mode prefer = .ok data) :
    selectedPrefix 7 4 2 (some 99) mode prefer 0 =
      productWindow 7 4 2 0 6 (hundredPolynomials savedFactors) := by
  simpa only [referencePolynomials_hundred, productWindow] using
    selectedPrefix_eq_arithmetic run 99

end WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour
