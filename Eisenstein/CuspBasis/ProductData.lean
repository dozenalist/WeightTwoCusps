module

/-! # Data for Eisenstein factors in the PARI/GP normalization -/

@[expose] public section

namespace WeightTwoCusps.Eisenstein.CuspBasis

/-- Modulus and Conrey label, with `(1, 1)` for the primitive trivial character. -/
abbrev Label := Nat × Nat

structure Factor where
  weight : Nat
  /-- Character on the weighted divisor. -/
  alpha : Label
  /-- Character on the complementary divisor. -/
  beta : Label
  dilation : Nat
  deriving Inhabited, BEq, ReflBEq, LawfulBEq, DecidableEq, Hashable, Repr

/-- The constant form of weight zero. A single Eisenstein series is represented
as a product with this right factor. -/
def Factor.unit : Factor := ⟨0, (1, 1), (1, 1), 1⟩

structure Product where
  left : Factor
  right : Factor
  deriving Inhabited, BEq, Hashable, Repr

end WeightTwoCusps.Eisenstein.CuspBasis
