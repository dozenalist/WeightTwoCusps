module

public import Eisenstein.CuspBasis.CyclotomicTables
public import HexRowReduce.Inverse

/-! # Generate a Fourier-minor inverse by exact row reduction -/

@[expose] public section

namespace WeightTwoCusps.Eisenstein.CuspBasis

theorem rationalRoot :
    ZMod.stdAddChar (1 : ZMod 1) ^ ([1] : Poly).length = cyclotomicValue 1 [1] := by
  simp [Subsingleton.elim (1 : ZMod 1) 0, Poly.val_cons, Poly.val_nil]

/-- Transport the checked identity from the literal minor to the Fourier entries. -/
theorem dualOfMinorEntries {d : ℕ} (dual minor actual : Matrix (Fin d) (Fin d) ℂ)
    (entries : ∀ i j, actual i j = minor i j)
    (check : ∀ i j, ∑ t, dual i t * minor t j = (1 : Matrix (Fin d) (Fin d) ℂ) i j)
    (i j : Fin d) : ∑ t, dual i t * actual t j = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
  simpa only [entries] using check i j

/-- Columns of multiplication by `p` on the rational power basis of
`ℚ[X]/(X^r - lower)`, beginning with the image of 1. -/
def multiplicationColumns (lower p : Poly) : Array (Array ℚ) := Id.run do
  let mut v := Poly.reduce lower p
  let mut cols := #[]
  for _ in [:lower.length] do
    cols := cols.push v.toArray
    v := Poly.reduce lower (0 :: v)
  return cols

/-- Produce a candidate in the same ascending power basis as the minor.
Rational matrices go directly to Hex. For field entries, invert the matrix of
the rational linear map on power-basis coordinates and read the images of the
constant basis vectors. The caller certifies the resulting left inverse with
`checkedDual` in the specified complex embedding. -/
def hexMinorInverse? (lower : Poly) (a : Array (Array Poly)) :
    Option (Array (Array Poly)) := do
  let n := a.size
  guard (a.all (·.size == n))
  if a.all (·.all (fun p => p.length ≤ 1)) then
    let matrix : Hex.Matrix ℚ n n := Hex.Matrix.ofFn fun i j =>
      ((a[i.val]!)[j.val]!).head?.getD 0
    let inv ← matrix.inverse?
    return Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n =>
      Poly.trim [inv[(i,j)]]
  let r := lower.length
  guard (r != 0)
  let blocks := a.map (·.map (multiplicationColumns lower))
  let matrix : Hex.Matrix ℚ (n*r) (n*r) := Hex.Matrix.ofFn fun i j =>
    let block := (blocks[i.val / r]!)[j.val / r]!
    (block[j.val % r]!)[i.val % r]?.getD 0
  let inv ← matrix.inverse?
  return Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n =>
    Poly.trim <| (List.range r).map fun k => inv[(i.val*r+k, j.val*r)]!

/-- An executable inverse with a proof of the left-inverse identity at every
complex root of the relation. The tactic quotes the candidate separately so the
kernel only has to check its product with the input matrix. -/
def certifiedMinorInverse? {d : ℕ} (lower : Poly) (a : Matrix (Fin d) (Fin d) Poly) :
    Option {b : Matrix (Fin d) (Fin d) Poly //
      ∀ z : ℂ, z ^ lower.length = Poly.evalAt z lower →
      ∀ i j, ∑ t, Poly.evalAt z (b i t) * Poly.evalAt z (a t j) =
        (1 : Matrix (Fin d) (Fin d) ℂ) i j} := do
  let rows ← hexMinorInverse? lower (Array.ofFn fun i => Array.ofFn (a i))
  let b : Matrix (Fin d) (Fin d) Poly := fun i j => (rows[i.val]!)[j.val]!
  if h : IsDual lower b a then
    return ⟨b, fun _ hr => checkedDualAt lower hr b a h⟩
  else failure

end WeightTwoCusps.Eisenstein.CuspBasis
