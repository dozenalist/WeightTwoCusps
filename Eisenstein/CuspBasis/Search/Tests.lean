module

import all Eisenstein.CuspBasis.Search
meta import all Eisenstein.CuspBasis.Search

/-! Reference values from the former PARI search, reduced at the first independent
Fourier degrees. Several checks extend past the Sturm bound. -/

open WeightTwoCusps.Eisenstein.CuspBasis WeightTwoCusps.Eisenstein.CuspBasis.Search

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search.Tests

private def rational (xs : Array ℚ) : Column :=
  xs.map (fun x => if x == 0 then [] else [x])

private def check (n k a order : Nat) (pivots : Array Nat) (expected : Array Column) :
    Except String BasisData := do
  let b ← basis n k a
  let last := expected[0]!.size - 1
  let actual ← b.qExpansion last
  let (cached, expanded) ← basisWithExpansion n k a (some last)
  unless cached.products == b.products && cached.coordinates == b.coordinates &&
      expanded == actual do
    throw s!"cached expansion disagrees at ({n}, {k}, {a}) through degree {last}"
  unless b.fieldOrder == order && b.pivotRows == pivots && actual == expected do
    throw s!"unexpected result for ({n}, {k}, {a}): {repr (b.fieldOrder, b.pivotRows, actual)}"
  return b

/-- With just G₄G₈ available, Δ requires the split T₂ column. -/
private def translatedDelta : Except String Unit := do
  let (tables, _) ← primitiveCharacters 1 (← characters 1)
  let ctx := FourierContext.ofOrder 1 tables
  let g (k : Nat) : Factor := ⟨k, (1, 1), (1, 1), 1⟩
  let single : Array ProductColumn := #[⟨1, ⟨g 4, g 8⟩⟩]
  let read : ColumnReader ctx := fun c last q => checkedFourierColumn ctx c last q
  if ((searchStage ctx read 12 2 1 1 single false false).run' {}).isOk then
    throw "one ordinary product cannot express Delta"
  let .found s xs ps _ ← (searchStage ctx read 12 2 1 1 single false true).run' {}
    | throw "expected a Hecke translate"
  let b : BasisData := ⟨1, 12, 1, 1, 1, s.terms, xs, ps.map (·.index)⟩
  unless b.products.map (·.prime) == #[1, 2] &&
      (← b.qExpansion 4) == #[rational #[0, 1, -24, 252, -1472]] do
    throw "incorrect translated expression for Delta"

/-- With only G₄G₈ in the initial catalogue, the single G₁₂ supplies the missing
ordinary column. In translate mode the original successful solve still wins. -/
private def singleDelta : Except String Unit := do
  let tt := levelOnePrimitiveCatalogue
  let ctx := FourierContext.ofOrder 1 tt.tables
  let singles := singleCandidates 1 12 1 2 tt levelOneCharacter
  let expected : ProductColumn := ⟨1, principalFactor 12, Factor.unit⟩
  unless singles.map Subtype.val == #[expected] do throw "missing full-level single G12"
  let first : ProductColumn := ⟨1, principalFactor 4, principalFactor 8⟩
  let products := (levelOneCandidates 12).extract 0 1
  let read : ColumnReader ctx := fun c last q => checkedFourierColumn ctx c last q
  for mode in [false, true] do
    let .found s xs _ _ ← (searchCatalogueStage ctx read 12 2 1 1 products
        (fun _ => singles) false mode fun _ h => h.translate).run' {}
      | throw "unexpected field widening"
    let second := if mode then {first with prime := 2} else expected
    unless s.terms == #[first, second] do throw "unexpected Delta columns"
    let b : BasisData := ⟨1, 12, 1, 1, 1, s.terms, xs, #[1]⟩
    unless (← b.qExpansion 4) == #[rational #[0, 1, -24, 252, -1472]] do
      throw "incorrect normalized Delta with the singleton fallback"
  let .found _ xs _ _ ← (searchCatalogueStage ctx read 12 2 1 1 #[]
      (fun _ => singles) false false (fun _ h => h.translate)
      (some fun _ => exhaustivePairs 1 12 1 2 tt levelOneCharacter)).run' {}
    | throw "exhaustive catalogue did not solve for Delta"
  unless xs.size == 1 do throw "wrong dimension from exhaustive catalogue"

/-- Both orientations of the odd character are distinct in weight three.
At squarefree level six every principal dilation is available. -/
private def singleFactors : Except String Unit := do
  let (cs, target) ← lookupTarget 4 3
  let cat ← primitiveCatalogue 4 cs.get
  let odd := (singleCandidates 4 3 2 5 cat target).map fun c => c.val.factors.left
  unless odd == #[⟨3, (1, 1), (4, 3), 1⟩, ⟨3, (4, 3), (1, 1), 1⟩] do
    throw "missing weight-three single series at level four"
  let (cs, target) ← lookupTarget 6 1
  let cat ← primitiveCatalogue 6 cs.get
  let principal := (singleCandidates 6 4 2 7 cat target).map fun c => c.val.factors.left
  unless principal == #[1, 2, 3, 6].map (fun t => ⟨4, (1, 1), (1, 1), t⟩) do
    throw "wrong principal single-series dilations at level six"

/-- Run the exact product, field, Fourier and coverage checks against the GP fixtures. -/
public def regressions : Except String Unit := do
  translatedDelta
  singleDelta
  singleFactors
  -- Compare the full-level specialization with the generic catalogue itself.
  -- Every admissible shape is preferred, so partitioning leaves this list in order.
  for k in [2:65] do
    let general := candidates 1 k 1 1 1 2 (by decide) #[levelOneCharacter]
      levelOnePrimitiveCatalogue levelOneCharacter #[(1, 0)]
    unless general.map Subtype.val == (levelOneCandidates k).map Subtype.val do
      throw s!"full-level candidate order differs at weight {k}"
    let singles := singleCandidates 1 k 1 2 levelOnePrimitiveCatalogue levelOneCharacter
    unless singles.map Subtype.val == (levelOneSingles k).map Subtype.val do
      throw s!"full-level single-series catalogue differs at weight {k}"
    let pairs := exhaustivePairs 1 k 1 2 levelOnePrimitiveCatalogue levelOneCharacter
    unless pairs.map Subtype.val == (levelOneCandidates k).map Subtype.val do
      throw s!"exhaustive full-level pair order differs at weight {k}"
  let delta ← check 1 12 1 1 #[1] #[rational #[0, 1, -24, 252, -1472, 4830]]
  let ts ← delta.terms 1
  unless ts.map (·.scalar) == #[[200/3], [-147]] &&
      ts.map (fun t => (t.factors.left.weight, t.factors.right.weight)) == #[(4, 8), (6, 6)] do
    throw "wrong product expression for Delta"
  -- Corrected weight two, weight one, field widening, and two nonreal embeddings.
  let _ ← check 8 3 3 2 #[1] #[rational #[0, 1, -2, -2, 4, 0, 4, 0, -8]]
  let _ ← check 11 2 1 10 #[1] #[rational #[0, 1, -2, -1, 2, 1, 2, -2, 0]]
  let _ ← check 5 5 2 4 #[1] #[#[[], [1], [-1,-1], [-6,6], [0,-14], [20,15]]]
  let _ ← check 13 3 2 12 #[1] #[#[[], [1], [-1,0,1,-1], [0,1,-1,1], [-1,-2,-1]]]
  -- PARI's original basis at level four has a nonidentity Fourier minor.
  let b ← check 4 7 3 2 #[1, 2] #[rational #[0, 1, 0, 8, -64], rational #[0, 0, 1, -4, 4]]
  for last in [none, some 0, some 2] do
    let (_, xs) ← basisWithExpansion 4 7 3 last
    unless xs == (← b.qExpansion (last.getD b.sturmBound)) do throw "incorrect cached Sturm prefix"
  let gp ← b.withFourierBasis #[rational #[0, 2, 4, 0], rational #[0, 4, -112, 480]]
  unless gp.coordinates == #[
    #[(1, [-8]), (2, [2]), (3, [16/3]), (4, [-2/3])],
    #[(1, [384]), (2, [24]), (3, [-256]), (4, [-8])]] do
    throw "failed to reproduce the original two GP product columns"
  let invalid ← b.qExpansion b.sturmBound
  if (b.withFourierBasis (invalid.set! 0 (invalid[0]!.set! 3 [9]))).isOk ||
      (b.withFourierBasis #[invalid[0]!, invalid[0]!]).isOk then
    throw "accepted an incorrect nonpivot degree or a dependent basis"
  -- Induction from modulus 9 to 27 changes the integer used as the Conrey label.
  let (tables, chars) ← primitiveCharacters 27 (← characters 27)
  unless (chars.find? (·.ambient.label.2 == 8)).map (·.primitive) == some (9, 2) do
    throw "wrong primitive inducing label"
  -- The unit group modulo 40 needs several generators. Changing one unit entry breaks
  -- multiplicativity while preserving the order bound and the value at one.
  let (_, ch) ← lookupTarget 40 3
  let corrupt := {ch with exponents := ch.exponents.set! 3 ((ch.exponent 3 + 1) % ch.order)}
  if TargetLaws 40 3 corrupt then throw "accepted a nonmultiplicative exponent table"
  let ctx := FourierContext.ofOrder 1 tables
  let f : Factor := ⟨2, (1, 1), (1, 1), 4⟩
  let translated : ProductColumn := ⟨5, ⟨f, f⟩⟩
  let col ← (fourierColumn ctx translated 6).run' {}
  unless col == rational #[63/32, 63/2, 441/2, 882, 4473/2, 3969, 6174] do
    throw "incorrect split-prime column"
  let translatedBasis := {delta with
    weight := 4
    products := #[translated]
    coordinates := #[#[(1, [1])]]}
  let literal ← translatedBasis.terms 1
  let expectedArgs : Array (Poly × (Nat × Nat × Nat)) :=
    #[([125], (5, 0, 1))] ++ (Array.range 5).map (fun r => ([1/5], (1, r, 5)))
  unless literal.map (fun t => (t.scalar, t.argument)) == expectedArgs do
    throw "incorrect affine translates"
  -- Both compatible parity and incompatible parity can give dimension zero.
  for (n, k, a) in [(1, 4, 1), (3, 3, 1), (101, 2, 2)] do
    let empty ← basis n k a
    unless empty.coordinates.isEmpty && empty.products.isEmpty do throw "expected dimension zero"
  for (n, k, a) in [(0, 4, 1), (1, 1, 1), (5, 3, 0), (8, 3, 2), (5, 4, 6)] do
    if (basis n k a).isOk then throw "accepted invalid parameters"
  -- The reference also fails its final Sturm check for this two-dimensional space.
  if (basis 37 2 1).isOk then throw "returned an incomplete basis at level 37"

run_cmd do
  if let .error message := regressions then throwError "{message}"

end WeightTwoCusps.Eisenstein.CuspBasis.Search.Tests
