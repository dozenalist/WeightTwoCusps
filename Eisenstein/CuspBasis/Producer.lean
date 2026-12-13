module

public meta import Eisenstein.CuspBasis.ProductData
public meta import Eisenstein.CuspBasis.Search
public meta import Eisenstein.CuspBasis.Search.CertifiedOutput
public meta import Lean.Data.Json

/-! # On-demand certificates from the native Lean product search -/

public meta section
open Lean
namespace WeightTwoCusps.Eisenstein.CuspBasis

structure CharacterData where
  level : Nat
  conrey : Nat
  order : Nat
  exponents : Array Int
  deriving FromJson, Inhabited

def label (j : Json) : Except String Label := do
  let #[f,a] ← j.getArr? | throw "invalid character descriptor"
  return (← f.getNat?, ← a.getNat?)

instance : FromJson Factor where
  fromJson? j := do
    let #[w,a,b,t] ← j.getArr? | throw "invalid Eisenstein factor descriptor"
    return ⟨← w.getNat?, ← label a, ← label b, ← t.getNat?⟩

instance : FromJson Product where
  fromJson? j := do
    let #[p,l,r] ← j.getArr? | throw "invalid product descriptor"
    unless (← p.getNat?) == 1 do throw "expected an ordinary product"
    return ⟨← fromJson? l, ← fromJson? r⟩

/-- Coefficients of a polynomial in the specified primitive root. -/
structure Scalar where
  coeffs : Array Rat
  deriving Inhabited

instance : FromJson Scalar where
  fromJson? j := do
    let coeffs ← (← j.getArr?).mapM fun p ↦ do
      let #[x,y] ← p.getArr? | throw "invalid rational coordinate"
      let some a := (← x.getStr?).toInt? | throw "invalid numerator"
      let some b := (← y.getStr?).toNat? | throw "invalid denominator"
      if h : b = 0 then throw "zero denominator"
      else return Rat.normalize a b h
    return ⟨coeffs⟩

structure Response where
  version : Nat
  level : Nat
  weight : Nat
  conrey : Nat
  dimension : Nat
  field_order : Nat
  sturm_bound : Nat
  upper_triangular : Nat
  integral : Nat
  count : Nat
  products : Array Product
  coordinates : Array (Array (Nat × Scalar))
  characters : Array CharacterData
  pivot_rows : Array Nat
  pivot_inverse : Array (Array Scalar)
  pivot_coeffs : Array (Array Scalar)
  prefixes : Array (Array Scalar)
  factor_denominators : Array (String × String)
  factor_constant_numerators : Array (String × String)
  integral_multipliers : Array (Array (Nat × String))
  square_products : Array Product
  square_coordinates : Array (Array (Nat × Scalar))
  root_lower : Array Int
  root_num : Array Nat
  root_den : Array Nat
  deriving FromJson

private def rational (p : Poly) : Except String ℚ :=
  match p with
  | [] => .ok 0
  | [q] => .ok q
  | _ => .error "cusp_basis: +integral needs rational product coordinates"

private def constant (ctx : Search.FourierContext) (f : Factor) : Except String ℚ := do
  unless ctx.tables[f.alpha]!.order ≤ 2 && ctx.tables[f.beta]!.order ≤ 2 do
    throw "cusp_basis: +integral needs integer-valued factor characters"
  rational (Search.factorReference ctx f 0)[0]!

/-- Use the sparse coordinates and the cached Fourier rows from the same Lean search.
Integral normalization clears the denominator of every summand, including the two
factor constants. Each column and its entire Fourier table receive the same scale. -/
def request (N k a : Nat) (expected : Option Nat) (upper integral : Bool) (includeInverse := true)
    (last : Option Nat := some 99) : CoreM Response := do
  let output ← ofExcept <| Search.certifiedBasisWithExpansion N k a last false true
  let (b, rows) := output.val
  let d := b.coordinates.size
  if let some n := expected then
    unless n == d do throwError "cusp_basis: the goal has Fin {n}, but Lean computed dimension {d}"
  let used := (Array.range b.products.size).filter fun i ↦
    b.coordinates.any (fun xs ↦ xs.any (fun t ↦ t.1 == i + 1))
  let products := used.map (fun i ↦ b.products[i]!.factors)
  let labels := ((N,a) :: products.toList.flatMap (fun t ↦
    [t.left.alpha, t.left.beta, t.right.alpha, t.right.beta])).eraseDups
  let tables ← ofExcept (Search.tablesForLabels labels)
  let characters := labels.toArray.map fun l ↦
    let c := tables[l]!
    CharacterData.mk l.1 l.2 c.order (c.exponents.map Int.ofNat)
  let ctx := Search.FourierContext.ofOrder b.fieldOrder tables
  let constants ← if integral then ofExcept <| products.mapM fun p ↦
      return (← constant ctx p.left, ← constant ctx p.right)
    else pure #[]
  let mut coordinates := #[]
  let mut prefixes := #[]
  let mut multipliers := #[]
  let mut scales := #[]
  for j in [:d] do
    let xs := b.coordinates[j]!.map fun (id, c) ↦ (used.idxOf (id - 1) + 1, c)
    let mut scale : Nat := 1
    let mut cleared := #[]
    if integral then
      for (id, c) in xs do
        let (l, r) := constants[id-1]!
        let q := (← ofExcept (rational c)) / (l.den * r.den : Nat)
        scale := scale.lcm q.den
        cleared := cleared.push (id, q)
      multipliers := multipliers.push (cleared.map fun (id, q) ↦ (id, toString (q * scale).num))
    let scalar (p : Poly) : Scalar := ⟨(Poly.scale scale p).toArray⟩
    coordinates := coordinates.push (xs.map fun (i,c) ↦ (i, scalar c))
    prefixes := prefixes.push (rows[j]!.map scalar)
    scales := scales.push scale
  let minor := (Array.range d).map fun i ↦ (Array.range d).map fun j ↦
    if i == j then Scalar.mk #[((scales[j]! : Nat) : ℚ)] else Scalar.mk #[]
  let inverse := if includeInverse then minor.map (fun row ↦ row.map fun s ↦
    ⟨s.coeffs.map (fun q ↦ q⁻¹)⟩) else #[]
  let m := b.fieldOrder
  let divs := (Search.divisors m).filter (· < m)
  let factors (sign : ℤ) := (divs.filter fun t ↦ ArithmeticFunction.moebius (m / t) == sign).toArray
  return {
    version := 1, level := N, weight := k, conrey := a, dimension := d,
    field_order := m, sturm_bound := b.sturmBound, upper_triangular := upper.toNat,
    integral := integral.toNat, count := last.getD b.sturmBound + 1, products, coordinates, characters,
    pivot_rows := b.pivotRows, pivot_inverse := inverse, pivot_coeffs := minor, prefixes,
    factor_denominators := constants.map (fun (l,r) ↦ (toString l.den, toString r.den)),
    factor_constant_numerators := constants.map (fun (l,r) ↦ (toString l.num, toString r.num)),
    integral_multipliers := multipliers, square_products := #[], square_coordinates := #[],
    root_lower := (TauCeti.cyclotomicCoeffs m).tail.reverse.toArray.map Neg.neg,
    root_num := factors 1, root_den := factors (-1) }

end WeightTwoCusps.Eisenstein.CuspBasis
