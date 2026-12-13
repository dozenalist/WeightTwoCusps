module
public import Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.SieveWindow

/-! # Reusing checked Fourier columns in the actual search stage -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private theorem divisorSieve_eq_entries (degree : ℕ) (constant : Poly) (terms : DivisorTerms) :
    divisorSieve degree constant terms = indexWindow (degree + 1) (sieveEntry terms constant) := by
  obtain ⟨size, entries⟩ := reference_entry constant terms degree
  apply Array.ext
  · simp [indexWindow, size]
  · intro i hi _
    rw [← getElem!_pos (divisorSieve degree constant terms) i hi, entries _ (by omega)]
    simp [indexWindow]

/-- Evaluate one ordinary factor from its two given character tables by exact divisor sums. -/
def factorFromCharacters (m : ℕ) (f : Factor) (last : ℕ) (a b : Character) : Column :=
  if f.weight = 0 then indexWindow (last + 1) fun i => if i = 0 then [1] else []
  else
    let degree := if corrected f then last else last / f.dilation
    let ctx := FourierContext.ofOrder m {}
    let constant := factorPoly (charData m a) (charData m b) f.weight 1 0
    let c := Poly.trim (Poly.reduce ctx.field.lower constant)
    dilateCoeffs f last (indexWindow (degree + 1) (sieveEntry (baseTerms ctx f.weight a b) c))

theorem factorReference_eq_fromCharacters (m : ℕ) (ts : Tables) (f : Factor) (last : ℕ) :
    factorReference (.ofOrder m ts) f last =
      factorFromCharacters m f last ts[f.alpha]! ts[f.beta]! := by
  unfold factorFromCharacters factorReference
  split <;> try rfl
  simp only [baseRequest, baseCoeffs, divisorSieve_eq_entries]
  rfl

/-- Compute a product window from four character tables, including both Hecke arguments. -/
def columnFromCharacters (m : ℕ) (c : ProductColumn) (last q : ℕ) (a b e f : Character) : Column :=
  let prec := q * c.prime * last
  heckeWindow c last q (productDiagonal (.ofOrder m)
    (prepareFactor (factorFromCharacters m c.factors.left prec a b))
    (prepareFactor (factorFromCharacters m c.factors.right prec e f)))

theorem columnReference_eq_fromCharacters (m : ℕ) (ts : Tables) (c : ProductColumn) (d q : ℕ) :
    columnReference (.ofOrder m ts) c d q = columnFromCharacters m c d q
      ts[c.factors.left.alpha]! ts[c.factors.left.beta]!
      ts[c.factors.right.alpha]! ts[c.factors.right.beta]! := by
  simp only [columnReference, columnFromCharacters, factorReference_eq_fromCharacters]
  rfl

/-- A cache-independent table of verified Fourier columns in any search field. -/
abbrev ReferenceReader (ctx : FourierContext) := (c : ProductColumn) → (last q : ℕ) →
  {v // v = columnReference ctx c last q}

/-- Use a verified table entry at its exact product, precision, and Hecke argument. -/
def withReferenceEntry {ctx : FourierContext} (rest : ReferenceReader ctx)
    (key : ProductColumn) (degree prime : ℕ) (v : Column)
    (h : v = columnReference ctx key degree prime) : ReferenceReader ctx :=
  fun c last q => if eq : c = key ∧ last = degree ∧ q = prime then
    ⟨v, by simpa only [eq.1, eq.2.1, eq.2.2] using h⟩
  else rest c last q

/-- Preserve every cache update while replacing the verified column by an equal table entry. -/
def readerWithCache {ctx : FourierContext} (read : ReferenceReader ctx) : ColumnReader ctx :=
  fun c d q cache => .ok (read c d q, cacheAfterColumn ctx c d q cache)

theorem readerWithCache_eq {ctx : FourierContext} (read : ReferenceReader ctx) :
    readerWithCache read = fun c d q => checkedFourierColumn ctx c d q := by
  funext c d q cache
  rw [show checkedFourierColumn ctx c d q cache = _ from checkedFourierColumn_run ctx c d q cache]
  exact congrArg Except.ok (Prod.ext (Subtype.ext (read c d q).property) rfl)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
