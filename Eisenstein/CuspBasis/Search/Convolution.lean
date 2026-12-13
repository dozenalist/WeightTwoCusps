module

public import Eisenstein.CuspBasis.Search.LinearAlgebra

/-! # Integer convolution of the power-basis coordinates of Fourier factors -/

@[expose] public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- One power of the primitive root across all Fourier degrees, with a common denominator. -/
structure IntegerChannel where
  numerators : Array ℤ
  denominator : ℕ

def IntegerChannel.ofArray (xs : Array ℚ) : IntegerChannel :=
  let den := xs.foldl (fun d q => d.lcm q.den) 1
  ⟨xs.map (fun q => q.num * (den / q.den : ℕ)), den⟩

/-- Transpose the coefficients into one integer sequence per power of the root. -/
def integerChannels : Nat → Column → List IntegerChannel
  | 0, _ => []
  | w + 1, v =>
    IntegerChannel.ofArray (v.map (·.headD 0)) :: integerChannels w (v.map List.tail)

def prepareFactor (v : Column) : List IntegerChannel :=
  integerChannels (v.foldl (fun w p => max w p.length) 0) v

def channelDiagonal (a b : IntegerChannel) (n : Nat) : ℚ :=
  let num := (n + 1).fold (fun i _ acc => acc + a.numerators[i]! * b.numerators[n-i]!) 0
  mkRat num (a.denominator * b.denominator)

/-- Accumulate Cauchy sums in the integers. Normalize once per output power and degree. -/
def integralDiagonal (right : List IntegerChannel) (n : Nat) : List IntegerChannel → Poly
  | [] => []
  | a :: as => Poly.add (right.map (channelDiagonal a · n)) (0 :: integralDiagonal right n as)

def productDiagonal (f : ValueField) (left right : List IntegerChannel) (n : Nat) : Poly :=
  Poly.trim (Poly.reduce f.lower (integralDiagonal right n left))

end WeightTwoCusps.Eisenstein.CuspBasis.Search
