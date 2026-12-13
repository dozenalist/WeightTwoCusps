module

public import Eisenstein.CuspBasis.Search.Certificate
public import Eisenstein.CuspBasis.Search.Candidates
public import Eisenstein.CuspBasis.Search.LevelOne
import all Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.Characters
import Mathlib.NumberTheory.PrimesCongruentOne

/-! # Generate cusp bases as exact sums of Eisenstein products

`basis N k a` computes cuspidal Fourier targets using the split-prime Eisenstein
eigenvalue and puts them in reduced echelon form. All span tests use degrees
zero through the Sturm bound, inclusive.
-/

-- The Sturm selector has one implementation for execution and kernel replay.
public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The independent terms retained so far, their Fourier columns and the reduced rows. -/
structure Span (ctx : FourierContext) (last : Nat) (P : ProductColumn → Prop) where
  terms : Array ProductColumn
  columns : Array Column
  rows : Echelon
  columns_eq : columns = terms.map (fun c ↦ columnReference ctx c last 1)
  admissible : ∀ c ∈ terms, P c

/-- Keep original product columns in encounter order. Their reduced Fourier
rows are only used to discard dependencies. -/
abbrev ColumnReader (ctx : FourierContext) := (c : ProductColumn) → (last q : Nat) →
  SearchM ctx {v // v = columnReference ctx c last q}

@[expose] def extend {P} (ctx : FourierContext) (read : ColumnReader ctx)
    (last : Nat) (span : Span ctx last P)
    (candidates : Array ProductColumn) (valid : ∀ c ∈ candidates, P c) :
    SearchM ctx {s : Span ctx last P // ∀ c ∈ span.terms, c ∈ s.terms} := do
  let mut kept : {s : Span ctx last P // ∀ c ∈ span.terms, c ∈ s.terms} := ⟨span, fun _ h ↦ h⟩
  for hc : c in candidates do
    let s := kept.val
    if s.rows.size == last + 1 then break
    let v ← read c last 1
    let rows ← insertColumn ctx.field (last + 1) s.rows v
    if rows.size > s.rows.size then
      kept := ⟨⟨s.terms.push c, s.columns.push v.val, rows, by
        rw [s.columns_eq, v.property, Array.map_push],
        fun t ht => (Array.mem_push.mp ht).elim (s.admissible t) (fun e => e ▸ valid c hc)⟩,
        fun t ht ↦ Array.mem_push.mpr (.inl (kept.property t ht))⟩
  return kept

@[expose] def cuspTargets {P} (ctx : FourierContext) (read : ColumnReader ctx)
    (k p last dim : Nat) (s : Span ctx last P)
    (start : Nat) (known : {rows // TargetRows ctx k p last s.terms rows}) :
    SearchM ctx {rows // TargetRows ctx k p last s.terms rows} := do
  let mut targets := known
  for idx in (List.finRange s.terms.size).drop start do
    if targets.val.size == dim then break
    let i := idx.val
    have hi' : i < s.terms.size := idx.isLt
    let c := s.terms[i]
    let hecke ← read c last p
    let cusp := differenceRow k p hecke.val s.columns[i]!
    match h : insertColumn ctx.field (last + 1) targets.val cusp with
    | .error e => throw e
    | .ok rows =>
      have hc : DifferenceSource ctx k p last s.terms cusp :=
        ⟨c, Array.getElem_mem hi', by
          simp [cusp, hecke.property, s.columns_eq, getElem!_pos, hi', c]⟩
      targets := ⟨rows, fun r hr ↦ .insert (.input hc) targets.property h r hr⟩
  return targets

private def sparse (v : Column) : Coordinates := Id.run do
  let mut result := #[]
  for i in [:v.size] do
    if !v[i]!.isEmpty then result := result.push (i + 1, v[i]!)
  return result

structure BasisData where
  level : Nat
  weight : Nat
  conrey : Nat
  sturmBound : Nat
  fieldOrder : Nat
  products : Array ProductColumn
  coordinates : Array Coordinates
  pivotRows : Array Nat
  deriving Inhabited, Repr

/-- Sparse rows evaluated against the defining Fourier columns, through the inclusive degree. -/
def referenceRows (ctx : FourierContext) (terms : Array ProductColumn)
    (xs : Array Coordinates) (degree : Nat) : Array Column :=
  let cols := terms.map (fun c ↦ columnReference ctx c degree 1)
  xs.map (coordinatePrefix ctx.field (degree + 1) cols)

private def expandProducts (ctx : FourierContext) (terms : Array ProductColumn)
    (coordinates : Array Coordinates) (last : Nat) :
    SearchM ctx {rows // rows = referenceRows ctx terms coordinates last} := do
  let ref := fun i : Nat ↦ columnReference ctx terms[i]! last 1
  let mut cache : Std.DHashMap Nat (fun i ↦ {col // col = ref i}) := {}
  for xs in coordinates do
    for (id, _) in xs do
      if id == 0 || id > terms.size then throw s!"invalid product index {id}"
      let i := id - 1
      unless cache.contains i do
        cache := cache.insert i (← checkedFourierColumn ctx terms[i]! last)
  -- Only referenced products are forced. The fallback gives the lookup a total specification.
  let read (i : Nat) := match cache.get? i with
    | some col => col
    | none => (⟨ref i, rfl⟩ : {col // col = ref i})
  let add (t : Nat × Poly) (v : Column) := match t.1 with
    | 0 => v
    | i+1 => if i < terms.size then v.zipWith (fun x y ↦ addVal x (ctx.field.mul t.2 y))
        (read i).val else v
  have eq (t v) : add t v =
      addTerm ctx.field (terms.map (fun c ↦ columnReference ctx c last 1)) v t := by
    obtain ⟨i, s⟩ := t
    cases i with
    | zero => rfl
    | succ i => by_cases hi : i < terms.size <;>
        simp [add, addTerm, hi, (read i).property, getElem!_pos]
  return ⟨coordinates.map (fun xs ↦ xs.foldr add (Array.replicate (last+1) [])), by
    rw [funext₂ eq]; rfl⟩

@[expose] def solveTargets (f : ValueField) (rs : Echelon) (width h d : Nat) :
    (count : Nat) → Option {xs : Array Coordinates // xs.size = count ∧
      ∀ j, j < count → ∃ v, solveColumn f rs width (pivotTarget h d j) = some v ∧
        xs[j]! = sparseCoordinates width v}
  | 0 => some ⟨#[], rfl, by omega⟩
  | n+1 => do
    let xs ← solveTargets f rs width h d n
    match hv : solveColumn f rs width (pivotTarget h d n) with
    | none => none
    | some v =>
      let x := sparseCoordinates width v
      return ⟨xs.val.push x, by simp [xs.property.1], by
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
        · have hj' : j < xs.val.size := xs.property.1.symm ▸ hj
          simpa [getElem!_pos, hj', Array.getElem_push_lt, Nat.lt_succ_of_lt hj'] using
            xs.property.2 j hj
        · exact ⟨v, hv, by simp [← xs.property.1, getElem!_pos, x]⟩⟩

@[expose] def coordinates? {P} {ctx : FourierContext} {k p last : Nat} (s : Span ctx last P)
    (targets : {rs // TargetRows ctx k p last s.terms rs}) :
    Except String (Option {xs // xs.size = targets.val.size ∧
      PrefixCertificate ctx k p last s.terms xs (pivotDegrees last targets.val)}) := do
  if s.terms.size < targets.val.size then return none
  let ps := pivotDegrees last targets.val
  let equations := s.columns.map (conditionColumn ctx.field targets.val ps)
  match hr : coordinateRows ctx.field (last + 1 + ps.size) equations with
  | .error e => throw e
  | .ok rs =>
    let some xs := solveTargets ctx.field rs s.terms.size (last+1) ps.size targets.val.size
      | return none
    return some ⟨xs.val, xs.property.1, targets.val, targets.property, rfl, xs.property.1, rs, by
      simpa only [equations, s.columns_eq] using hr, fun j => by
        simpa only [ps, Fin.getElem_fin, getElem!_pos xs.val j.val j.isLt] using
          xs.property.2 j.val (by simpa only [← xs.property.1] using j.isLt)⟩

inductive Stage (ctx : FourierContext) (k p last dim : Nat) (P : ProductColumn → Prop) where
  | found (span : Span ctx last P) (coordinates : Array Coordinates) (targets : Echelon)
      (certificate : coordinates.size = dim ∧
        PrefixCertificate ctx k p last span.terms coordinates (pivotDegrees last targets))
  | widen

@[expose] def searchStage (ctx : FourierContext) (read : ColumnReader ctx) (k p last dim : Nat)
    (terms : Array ProductColumn) (canWiden allowTranslates : Bool)
    (P : ProductColumn → Prop := fun _ => True) (valid : ∀ c ∈ terms, P c := by intros; trivial)
    (translated : ∀ c, P c → P { c with prime := p } := by intros; trivial) :
    SearchM ctx (Stage ctx k p last dim P) := do
  let kept ← extend ctx read last ⟨#[], #[], #[], by simp, by simp⟩ terms valid
  let ordinary := kept.val
  let targets ← cuspTargets ctx read k p last dim ordinary 0 ⟨#[], by simp [TargetRows]⟩
  if h : targets.val.size = dim then
    if let some xs ← coordinates? ordinary targets then
      return .found ordinary xs.val targets.val ⟨xs.property.1.trans h, xs.property.2⟩
  if canWiden then return .widen
  if !allowTranslates then
    let mut joint := ordinary.rows
    for r in targets.val do joint ← insertColumn ctx.field (last + 1) joint r.row
    if targets.val.size == dim then
      let represented := ordinary.rows.size + dim - joint.size
      throw s!"same-level products represent {represented} of {dim} cusp dimensions"
    let count := targets.val.size
    throw s!"same-level products generated only {count} of {dim} cuspidal Hecke directions"
  let withHecke ← extend ctx read last ordinary (ordinary.terms.map fun c : ProductColumn ↦
    {c with prime := p}) (by
      intro c hc
      obtain ⟨t, ht, rfl⟩ := Array.mem_map.mp hc
      exact translated _ (ordinary.admissible _ ht))
  let targets ← cuspTargets ctx read k p last dim withHecke.val ordinary.terms.size
    ⟨targets.val, targets.property.mono withHecke.property⟩
  if h : targets.val.size = dim then
    if let some xs ← coordinates? withHecke.val targets then
      return .found withHecke.val xs.val targets.val ⟨xs.property.1.trans h, xs.property.2⟩
  throw s!"product span failed the final Sturm check for dimension {dim}"

/-- Keep the original selection whenever it succeeds. At the last field tier,
include single Eisenstein series if the original columns did not suffice.
Both attempts use the same translate flag and encounter order for products. -/
@[expose] def searchCatalogueStage {P : ProductColumn → Prop} (ctx : FourierContext)
    (read : ColumnReader ctx) (k p last dim : Nat)
    (products : Array {c // P c}) (singles : Unit → Array {c // P c})
    (canWiden allowTranslates : Bool) (translated : ∀ c, P c → P { c with prime := p })
    (exhaustive : Option (Unit → Array {c // P c}) := none) :
    SearchM ctx (Stage ctx k p last dim P) := fun cache =>
  let run (cs : Array {c // P c}) :=
    (searchStage ctx read k p last dim (cs.map Subtype.val) canWiden allowTranslates P
      (fun c hc => by obtain ⟨t, _, rfl⟩ := Array.mem_map.mp hc; exact t.property)
      translated).run cache
  match run products with
  | .ok s => .ok s
  | .error e =>
    if canWiden || k < 3 then .error e
    else
      let extra := singles ()
      match run (products ++ extra) with
      | .ok s => .ok s
      | .error e => match exhaustive with
        | none => .error e
        | some pairs => run (pairs () ++ extra)

/-- The character used in the dimension formula and the full ambient catalogue. -/
def lookupTarget (n conrey : Nat) : Except String (Thunk (Array Character) × Character) :=
  characterCatalogue n conrey

theorem lookupTarget_laws {n a cs c} (h : lookupTarget n a = .ok (cs, c)) :
    TargetLaws n a c := characterCatalogue_laws h

@[expose] def BasisData.HasCertifiedPrefixes (b : BasisData) (chars : Array Character)
    (target : Character) : Prop :=
  b.coordinates.size = 0 ∨ ∃ tables induced p,
    primitiveCharacters b.level chars = .ok (tables, induced) ∧ b.fieldOrder ≠ 0 ∧
    p.Prime ∧ p ≡ 1 [MOD b.level] ∧
    Metadata b.level b.weight b.fieldOrder p tables target b.products ∧
    PrefixCertificate (.ofOrder b.fieldOrder tables)
      b.weight p b.sturmBound b.products b.coordinates b.pivotRows

/-- A subwindow of the certified Sturm columns, or a fresh evaluation in the same field. -/
def BasisData.HasExpansion (b : BasisData) (chars : Array Character) (degree : Nat)
    (rows : Array Column) : Prop :=
  (b.coordinates.size = 0 ∧ rows = #[]) ∨ ∃ tables induced precision,
    primitiveCharacters b.level chars = .ok (tables, induced) ∧ degree ≤ precision ∧
    rows = (referenceRows (.ofOrder b.fieldOrder tables) b.products b.coordinates precision).map
      (fun col ↦ col.extract 0 (degree + 1))

private structure Found (n k a last dim : Nat) (chars : Array Character) (target : Character) where
  order : Nat
  products : Array ProductColumn
  coordinates : Array Coordinates
  pivots : Array Nat
  expand (degree : Nat) : {rows //
    (BasisData.mk n k a last order products coordinates pivots).HasExpansion chars degree rows}
  count : coordinates.size = dim
  valid : (BasisData.mk n k a last order products coordinates pivots).HasCertifiedPrefixes
    chars target

private def cachedRows (ctx : FourierContext) (terms : Array ProductColumn)
    (xs : Array Coordinates) (degree : Nat) (cache : FourierCache ctx) :
    {rows // rows = referenceRows ctx terms xs degree} :=
  match (expandProducts ctx terms xs degree).run' cache with
  | .ok rows => rows
  | .error _ => ⟨_, rfl⟩

@[expose] def levelOneRows (read : LevelOneReader) (terms : Array ProductColumn)
    (xs : Array Coordinates) (degree : Nat) :
    {rows // rows = referenceRows (.ofOrder 1 levelOneTables) terms xs degree} :=
  let cols := terms.map (fun c => (read c degree 1).val)
  ⟨xs.map (coordinatePrefix (FourierContext.ofOrder 1 levelOneTables).field (degree + 1) cols), by
    simp only [cols, (read _ _ _).property, referenceRows]⟩

private def finishStage {n k a last dim m p : Nat} {chars target tables induced}
    (prim : primitiveCharacters n chars = .ok (tables, induced))
    (hm : m ≠ 0) (hd : target.order ∣ m) (hp : p.Prime) (split : p ≡ 1 [MOD n])
    (s : Span (.ofOrder m tables) last (Admissible n k m p tables target))
    (xs : Array Coordinates) (targets : Echelon)
    (cert : xs.size = dim ∧ PrefixCertificate (.ofOrder m tables) k p last s.terms xs
      (pivotDegrees last targets))
    (wide : (terms : Array ProductColumn) → (xs : Array Coordinates) →
        (degree : Nat) → FourierCache (.ofOrder m tables) →
        {rows // rows = referenceRows (.ofOrder m tables) terms xs degree})
    (cache : FourierCache (.ofOrder m tables)) :
    Found n k a last dim chars target :=
  let ctx := FourierContext.ofOrder m tables
  let b := BasisData.mk n k a last m s.terms xs (pivotDegrees last targets)
  let expand (degree : Nat) : {rows // b.HasExpansion chars degree rows} := Id.run do
    if h : degree ≤ last then
      return ⟨xs.map (fun x ↦ (coordinatePrefix ctx.field (last + 1) s.columns x).extract 0
        (degree + 1)), .inr ⟨tables, _, last, prim, h, by
          simp [b, referenceRows, s.columns_eq, Array.map_map, Function.comp_def, ctx]⟩⟩
    let rows := wide s.terms xs degree cache
    return ⟨rows.val.map (·.extract 0 (degree + 1)), .inr ⟨tables, _, degree,
      prim, le_rfl, congrArg _ rows.property⟩⟩
  ⟨m, s.terms, xs, pivotDegrees last targets, expand, cert.1,
    Or.inr ⟨tables, _, p, prim, hm, hp, split,
      ⟨hd, fun c hc => (s.admissible c hc).1, fun c hc => (s.admissible c hc).2⟩, cert.2⟩⟩

structure Selected (k a last dim : ℕ) where
  products : Array ProductColumn
  coordinates : Array Coordinates
  pivots : Array ℕ
  count : coordinates.size = dim
  valid : (BasisData.mk 1 k a last 1 products coordinates pivots).HasCertifiedPrefixes
    #[levelOneCharacter] levelOneCharacter

@[expose] def Selected.data {k a last d} (s : Selected k a last d) : BasisData :=
  ⟨1, k, a, last, 1, s.products, s.coordinates, s.pivots⟩

@[expose] def expandedLevelOne (read : LevelOneReader) (b : BasisData) (degree : ℕ) :
    Array Column :=
  ((levelOneRows read b.products b.coordinates degree).val).map (·.extract 0 (degree+1))

/-- Supply the single full-level tier to the same elimination and coordinate solver. -/
@[expose] def findLevelOne (k a last dim : ℕ) (allowTranslates : Bool)
    (read : LevelOneReader) :
    Except String (Selected k a last dim) := do
  let fresh := levelOneCandidates k
  let (stage, _) ← (searchCatalogueStage _ (fun c l q => pure (read c l q)) k 2 last dim fresh
    (fun _ => levelOneSingles k) false allowTranslates (fun _ h => h.translate)).run {}
  match stage with
  | .found s xs targets cert =>
    return ⟨s.terms, xs, pivotDegrees last targets, cert.1, by
      exact Or.inr ⟨levelOneTables, levelOnePrimitiveCatalogue.induced.map Subtype.val, 2,
        rfl, Nat.one_ne_zero, Nat.prime_two, Nat.modEq_one, ⟨dvd_refl _,
          fun c hc => (s.admissible c hc).1, fun c hc => (s.admissible c hc).2⟩, cert.2⟩⟩
  | .widen => throw "exhausted the character fields"

/-- Field tiers visited by the selector, starting with the smallest preferred field. -/
def fieldOrders (chars : Array Character) (r : Nat) (hr : 0 < r) :
    Nat × List {m : Nat // 0 < m ∧ r ∣ m} :=
  let exponent := chars.foldl (fun m c => m.lcm c.order) r
  have dvd (cs : List Character) (a : Nat) : a ∣ cs.foldl (fun m c => m.lcm c.order) a := by
    induction cs generalizing a with
    | nil => exact dvd_refl _
    | cons c cs ih => exact (Nat.dvd_lcm_left ..).trans (ih _)
  have de : r ∣ exponent := by simpa [exponent] using dvd chars.toList r
  let initial := exponent.gcd ((2 : Nat).lcm r)
  let first : {m : Nat // 0 < m ∧ r ∣ m} := ⟨initial,
    Nat.gcd_pos_of_pos_right _ (Nat.lcm_pos (by decide) hr),
    Nat.dvd_gcd de (Nat.dvd_lcm_right ..)⟩
  let primes := (exponent / initial).primeFactorsList
  (exponent, primes.attach.scanl (fun m p => ⟨m.val * p.val,
    Nat.mul_pos m.property.1 (Nat.prime_of_mem_primeFactorsList p.property).pos,
    m.property.2.trans (dvd_mul_right ..)⟩) first)

/-- Disjoint support at the cusp denominators makes individual products cuspidal
and often gives smaller denominator-clearing factors for an integral basis. -/
private def disjointSupport (ds : List Nat) (c : ProductColumn) : Bool :=
  let allows (f : Factor) (d : Nat) :=
    let v := (d.gcd f.dilation) * f.alpha.1
    d % v == 0 && (d / v).gcd f.beta.1 == 1
  3 ≤ c.factors.left.weight && 3 ≤ c.factors.right.weight &&
    !ds.any (fun d ↦ allows c.factors.left d && allows c.factors.right d)

private def findProducts (n k conrey last dim : Nat) (hn : n ≠ 0)
    (allowTranslates preferCertifiable : Bool) (getChars : Thunk (Array Character))
    (target : Character) (positive : 0 < target.order) :
    Except String (Found n k conrey last dim getChars.get target) := do
    if hz : dim = 0 then
      return ⟨target.order, #[], #[], #[], fun _ => ⟨#[], .inl ⟨rfl, rfl⟩⟩, hz.symm, Or.inl rfl⟩
    if hone : n = 1 ∧ getChars.get = #[levelOneCharacter] ∧ target = levelOneCharacter then
      let read := levelOneColumnFor k
      -- All full-level factors have conductor and dilation one, so the preference
      -- partition preserves the complete encounter order. Translates are a fallback.
      let result ← match findLevelOne k conrey last dim false read with
        | .ok b => pure b
        | .error e => if allowTranslates then findLevelOne k conrey last dim true read else .error e
      return ⟨1, result.products, result.coordinates, result.pivots,
        fun degree => ⟨expandedLevelOne read result.data degree, Or.inr ⟨levelOneTables,
          levelOnePrimitiveCatalogue.induced.map Subtype.val, degree, by rw [hone.1, hone.2.1]; rfl,
          le_rfl, congrArg _ (levelOneRows read _ _ _).property⟩⟩,
        result.count, by simpa only [hone.1, hone.2.1, hone.2.2] using result.valid⟩
    let chars := getChars.get
    let tableResult ← match ht : primitiveCatalogue n chars with
      | .error e => throw e
      | .ok v => pure (⟨v, ht⟩ : {x // primitiveCatalogue n chars = .ok x})
    let tables := tableResult.val.tables
    let (exponent, orders) := fieldOrders chars target.order positive
    let p := Nat.find (Nat.exists_prime_gt_modEq_one n hn)
    let mut previous := 0
    let mut tiers := #[]
    for order in orders do
      let m := order.val
      let ctx := FourierContext.ofOrder m tables
      tiers := tiers.push (m, previous)
      let fresh := candidates n k conrey exponent m p order.property.1
        chars tableResult.val target tiers
      let fresh := if preferCertifiable && k ≥ 4 then
          let easyFactor (f : Factor) := f.alpha.1 == 1 && f.beta.1 == 1
          let ds := divisors n
          let (easy, rest) := fresh.partition fun c ↦
            if conrey == 1 then easyFactor c.val.factors.left && easyFactor c.val.factors.right
            else k ≥ 6 && disjointSupport ds c.val
          easy ++ rest
        else fresh
      let search := searchCatalogueStage ctx (fun c l q => checkedFourierColumn ctx c l q)
        k p last dim fresh (fun _ => singleCandidates n k m p tableResult.val target)
        (m != exponent) allowTranslates (fun _ h => h.translate)
        (some fun _ => exhaustivePairs n k m p tableResult.val target)
      let (stage, cache) ← search.run {}
      match stage with
      | .found s xs targets cert =>
        have hp := Nat.find_spec (Nat.exists_prime_gt_modEq_one n hn)
        have data := tableResult.property
        have prim : primitiveCharacters n chars =
            .ok (tables, tableResult.val.induced.map Subtype.val) := by
          simp [primitiveCharacters, data, tables, bind, Except.bind, pure, Except.pure]
        return finishStage prim order.property.1.ne' order.property.2 hp.1 hp.2.2 s xs targets cert
          (cachedRows ctx) cache
      | .widen => previous := m
    throw "exhausted the character fields"

/-- Generate a Fourier-echelon basis with monic pivots. At the final field,
`allowTranslates` permits split-prime Hecke translates if ordinary products
do not suffice. Dimension zero returns an empty basis. -/
private def searchBasis (n k conrey : Nat) (allowTranslates preferCertifiable : Bool) :
    Except String ((b : BasisData) × ((degree : Nat) → {rows //
      ∃ cs c, lookupTarget n conrey = .ok (cs, c) ∧ b.HasExpansion cs.get degree rows})) :=
  if hn : n = 0 then .error "level must be positive"
  else if k < 2 then .error "weight must be at least two"
  else if conrey == 0 || conrey > n || conrey.gcd n != 1 then
    .error s!"invalid Conrey label for level {n}"
  else do
    match h : lookupTarget n conrey with
    | .error e => throw e
    | .ok (chars, target) =>
      let dim ← dimension k target
      let last := k * ⌊CharacterDimension.indexTerm n⌋₊ / 12
      let out ← findProducts n k conrey last dim hn allowTranslates preferCertifiable chars target
        (lookupTarget_laws h).2.1
      return ⟨⟨n, k, conrey, last, out.order, out.products, out.coordinates, out.pivots⟩,
        fun degree ↦ ⟨(out.expand degree).val, chars, target, h, (out.expand degree).property⟩⟩

/-- Generate the ordered sparse product expressions. With `preferCertifiable`, try
conductor-one dilations for principal targets and disjoint cusp support for
nonprincipal ones first. -/
def basis (n k : Nat) (conrey := 1) (allowTranslates := true) (preferCertifiable := false) :
    Except String BasisData :=
  Sigma.fst <$> searchBasis n k conrey allowTranslates preferCertifiable

/-- Generate a basis and expand it in the same character field and Fourier cache.
The Sturm prefix is already available upon finding the basis. -/
def basisWithExpansion (n k : Nat) (conrey := 1) (last : Option Nat := none)
    (allowTranslates := true) (preferCertifiable := false) :
    Except String (BasisData × Array Column) := do
  let ⟨b, expand⟩ ← searchBasis n k conrey allowTranslates preferCertifiable
  return (b, (expand (last.getD b.sturmBound)).val)

theorem basisWithExpansion_spec {n k a last mode prefer b rows}
    (h : basisWithExpansion n k a last mode prefer = .ok (b, rows)) :
    ∃ cs c, lookupTarget n a = .ok (cs, c) ∧
      b.HasExpansion cs.get (last.getD b.sturmBound) rows := by
  cases e : searchBasis n k a mode prefer with
  | error => simp [basisWithExpansion, e, bind, Except.bind] at h
  | ok result =>
    obtain ⟨out, expand⟩ := result
    simp only [basisWithExpansion, e, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (expand _).property

theorem basisWithExpansion_basis {n k a last mode prefer b rows}
    (h : basisWithExpansion n k a last mode prefer = .ok (b, rows)) :
    basis n k a mode prefer = .ok b := by
  cases e : searchBasis n k a mode prefer with
  | error => simp [basisWithExpansion, e, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨out, expand⟩ := pair
    simp only [basisWithExpansion, e, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    simpa [basis, e, Functor.map, Except.map] using h.1

/-- Expanding a successfully selected basis is total at every requested degree. -/
theorem basisWithExpansion_of_basis {n k a last mode prefer b}
    (h : basis n k a mode prefer = .ok b) :
    ∃ rows, basisWithExpansion n k a last mode prefer = .ok (b, rows) := by
  cases e : searchBasis n k a mode prefer with
  | error => simp [basis, e, Functor.map, Except.map] at h
  | ok pair =>
    obtain ⟨out, expand⟩ := pair
    simp only [basis, e, Functor.map, Except.map, Except.ok.injEq] at h
    subst b
    exact ⟨(expand (last.getD out.sturmBound)).val, by
      simp [basisWithExpansion, e, bind, Except.bind, pure, Except.pure]⟩

/-- At full level every ordinary candidate is in the preferred bucket. Once the
ordinary solver succeeds, all four flag settings return exactly the same record. -/
theorem basis_levelOne_flags {k d : ℕ} {b : BasisData} (hk : 2 ≤ k)
    (dim : dimension k levelOneCharacter = .ok d) (run : basis 1 k 1 false true = .ok b)
    (mode prefer : Bool) : basis 1 k 1 mode prefer = .ok b := by
  let cs := Thunk.mk fun _ : Unit => #[levelOneCharacter]
  let last := k * ⌊CharacterDimension.indexTerm 1⌋₊ / 12
  let find (m f : Bool) := findProducts 1 k 1 last d (by decide) m f cs levelOneCharacter
    levelOneCharacter_laws.2.1
  let data (out : Found 1 k 1 last d cs.get levelOneCharacter) : BasisData :=
    ⟨1, k, 1, last, out.order, out.products, out.coordinates, out.pivots⟩
  have reduce (m f) : basis 1 k 1 m f = (find m f).map data := by
    cases e : find m f <;> dsimp only [find, cs, last] at e <;>
      simp [basis, searchBasis, Nat.not_lt.mpr hk, lookupTarget, characterCatalogue, dim,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map, e, data, last]
  rw [reduce] at run ⊢
  by_cases hz : d = 0
  · simpa [find, findProducts, hz] using run
  have one : cs.get = #[levelOneCharacter] := rfl
  cases h : findLevelOne k 1 last d false (levelOneColumnFor k) with
  | error e => simp [find, findProducts, hz, one, h, Except.map, bind, Except.bind] at run
  | ok v => simpa [find, findProducts, hz, one, h, bind, Except.bind, pure, Except.pure] using run

/-- The selector stops at the Sturm bound. The wider Fourier window is independent. -/
@[expose] def selectLevelOne (k d : ℕ) (read : LevelOneReader) : Except String BasisData :=
  Selected.data <$> findLevelOne k 1 (k / 12) d false read

def replayLevelOne (k d degree : ℕ) (read : LevelOneReader) :=
  (selectLevelOne k d read).map (fun b => (b, expandedLevelOne read b degree))

theorem basisWithExpansion_levelOne {k d degree : ℕ} (hk : 2 ≤ k) (hd : d ≠ 0)
    (dim : dimension k levelOneCharacter = .ok d)
    (index : ⌊CharacterDimension.indexTerm 1⌋₊ = 1) (read : LevelOneReader) :
    basisWithExpansion 1 k 1 (some degree) false true = replayLevelOne k d degree read := by
  have eq : read = levelOneColumnFor k := by
    funext c l q
    exact Subtype.ext ((read c l q).property.trans (levelOneColumnFor k c l q).property.symm)
  subst read
  let cs := Thunk.mk fun _ : Unit => #[levelOneCharacter]
  let last := k * ⌊CharacterDimension.indexTerm 1⌋₊ / 12
  unfold replayLevelOne selectLevelOne
  rw [← show last = k / 12 by simp [last, index]]
  cases e : findLevelOne k 1 last d false (levelOneColumnFor k) with
  | error msg =>
    have hf : findProducts 1 k 1 last d (by decide) false true cs levelOneCharacter
        levelOneCharacter_laws.2.1 = .error msg := by
      simp [findProducts, hd, show cs.get = #[levelOneCharacter] from rfl, e, bind, Except.bind]
    simp [basisWithExpansion, searchBasis, show ¬ k < 2 by omega, lookupTarget,
      characterCatalogue, dim, bind, Except.bind, Functor.map, Except.map]
    rw [hf]
  | ok s =>
    let found : Found 1 k 1 last d cs.get levelOneCharacter :=
      ⟨1, s.products, s.coordinates, s.pivots, fun deg =>
        ⟨expandedLevelOne (levelOneColumnFor k) s.data deg,
          Or.inr ⟨levelOneTables, _, deg, by rfl, le_rfl,
            congrArg _ (levelOneRows _ _ _ _).property⟩⟩,
        s.count, s.valid⟩
    have hf : findProducts 1 k 1 last d (by decide) false true cs levelOneCharacter
        levelOneCharacter_laws.2.1 = .ok found := by
      simp [findProducts, hd, show cs.get = #[levelOneCharacter] from rfl, e, bind, Except.bind,
        pure, Except.pure]
      rfl
    simp [basisWithExpansion, searchBasis, show ¬ k < 2 by omega, lookupTarget,
      characterCatalogue, dim, bind, Except.bind, Functor.map, Except.map]
    rw [hf]
    rfl

private theorem basis_ok_result {n k a : Nat} {translate prefer : Bool} {b : BasisData}
    (h : basis n k a translate prefer = .ok b) :
    n ≠ 0 ∧ 2 ≤ k ∧ b.level = n ∧ b.weight = k ∧ b.conrey = a ∧
      b.sturmBound = k * ⌊CharacterDimension.indexTerm n⌋₊ / 12 ∧
      ∃ chars c, lookupTarget n a = .ok (chars, c) ∧ dimension k c = .ok b.coordinates.size ∧
        b.HasCertifiedPrefixes chars.get c := by
  unfold basis searchBasis at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  next => contradiction
  next chars c ht =>
    cases hd : dimension k c with
    | error => simp [hd, bind, Except.bind] at h
    | ok dim =>
      cases hf : findProducts n k a (k * ⌊CharacterDimension.indexTerm n⌋₊ / 12) dim
          (by assumption) translate prefer chars c (lookupTarget_laws ht).2.1 with
      | error => simp [hd, hf, bind, Except.bind] at h
      | ok out =>
        simp only [hd, hf, bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
          Except.ok.injEq] at h
        subst b
        exact ⟨by assumption, by omega, rfl, rfl, rfl, rfl, chars, c, ht,
          by simpa only [out.count] using hd, out.valid⟩

/-- Parameters and cardinality of the actual return value, in both search modes. -/
theorem basis_ok_parameters {n k a : Nat} {translate prefer : Bool} {b : BasisData}
    (h : basis n k a translate prefer = .ok b) :
    n ≠ 0 ∧ 2 ≤ k ∧ b.level = n ∧ b.weight = k ∧ b.conrey = a ∧
      b.sturmBound = k * ⌊CharacterDimension.indexTerm n⌋₊ / 12 ∧
      ∃ chars c, lookupTarget n a = .ok (chars, c) ∧ dimension k c = .ok b.coordinates.size := by
  obtain ⟨hn, hk, hl, hw, ha, hs, cs, c, ht, hd, _⟩ := basis_ok_result h
  exact ⟨hn, hk, hl, hw, ha, hs, cs, c, ht, hd⟩

/-- The sparse expressions returned on success exactly reconstruct rows generated by split
Hecke differences. Their returned pivot minor is the identity. -/
theorem basis_ok_prefixes {n k a : Nat} {translate prefer : Bool} {b : BasisData}
    (h : basis n k a translate prefer = .ok b) :
    ∃ cs c, lookupTarget n a = .ok (cs, c) ∧ b.HasCertifiedPrefixes cs.get c := by
  obtain ⟨_, _, _, _, _, _, cs, c, ht, _, hc⟩ := basis_ok_result h
  exact ⟨cs, c, ht, hc⟩

/-- Expand the returned product expressions at infinity, one vector per form,
including both the constant and `q^last` as in `ep_qexp`. -/
def BasisData.qExpansion (b : BasisData) (last : Nat) : Except String (Array Column) := do
  if b.coordinates.isEmpty then return #[]
  let tables ← tablesForLabels (b.products.toList.flatMap ProductColumn.labels)
  let ctx := FourierContext.ofOrder b.fieldOrder tables
  Subtype.val <$> (expandProducts ctx b.products b.coordinates last).run' {}

/-- Express a specified ordered cusp basis, for example PARI's `mfcoefs` columns,
in the discovered products. The input uses this result's power basis and includes
every degree from 0 through the Sturm bound. -/
def BasisData.withFourierBasis (b : BasisData) (targets : Array Column) :
    Except String BasisData := do
  let d := b.coordinates.size
  let height := b.sturmBound + 1
  if targets.size != d || targets.any (·.size != height) then
    throw s!"expected {d} Fourier columns of length {height}"
  let f := ValueField.ofOrder b.fieldOrder
  let rows ← coordinateRows f height (← b.qExpansion b.sturmBound)
  let mut independent := #[]
  let mut xs := #[]
  for t in targets do
    let v := t.map fun c => Poly.trim (Poly.reduce f.lower c)
    let some coeffs := solveColumn f rows d v | throw "target lies outside the cusp span"
    independent ← insertColumn f height independent v
    let mut products := Array.replicate b.products.size []
    for i in [:d] do
      for (id, c) in b.coordinates[i]! do
        products := products.modify (id - 1) (addVal · (f.mul coeffs[i]! c))
    xs := xs.push (sparse products)
  if independent.size != d then throw "target columns are linearly dependent"
  return {b with coordinates := xs, pivotRows := independent.map (·.index)}

structure LiteralTerm where
  scalar : Poly
  factors : Product
  /-- Both factors are evaluated at `(a*z+b)/d`. -/
  argument : Nat × Nat × Nat
  deriving Inhabited, Repr

/-- Expand one one-based basis column into literal affine translates as in `ep_terms`. -/
def BasisData.terms (b : BasisData) (j : Nat) : Except String (Array LiteralTerm) := do
  if j == 0 || j > b.coordinates.size then throw s!"invalid basis index {j}"
  let mut result := #[]
  for (id, c) in b.coordinates[j - 1]! do
    if id == 0 || id > b.products.size then throw s!"invalid product index {id}"
    let term := b.products[id - 1]!
    let p := term.prime
    if p == 1 then
      result := result.push ⟨c, term.factors, (1, 0, 1)⟩
    else
      result := result.push ⟨Poly.scale (p ^ (b.weight - 1) : Nat) c, term.factors, (p, 0, 1)⟩
      for r in [:p] do
        result := result.push ⟨Poly.scale (1 / (p : ℚ)) c, term.factors, (1, r, p)⟩
  return result

end WeightTwoCusps.Eisenstein.CuspBasis.Search
