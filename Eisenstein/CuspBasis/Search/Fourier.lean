module

public import Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.Characters
public import Eisenstein.CuspBasis.Search.Convolution
import Eisenstein.CuspBasis.Search.PackedConvolution
public import Eisenstein.CuspBasis.Search.SieveWindow

/-! # Fourier columns of primitive Eisenstein products and their Hecke translates -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- GP's `[p,F,H]`, with `p = 1` for the ordinary product. -/
structure ProductColumn where
  prime : Nat
  factors : Product
  deriving Inhabited, BEq, Repr

structure FourierContext where
  field : ValueField
  roots : Array Poly
  tables : Tables

@[expose] def FourierContext.ofOrder (m : Nat) (tables : Tables) : FourierContext :=
  let field := ValueField.ofOrder m
  ⟨field, field.roots, tables⟩

def charData (m : Nat) (c : Character) : CharData :=
  ⟨c.label.1, m / c.order, c.exponents.toList⟩

/-- Coefficients of the Bernoulli polynomial, in descending order. -/
def bernoulliCoeffs (k : Nat) : Array ℚ :=
  let bs := Tactic.bernoulliTable (k + 1)
  (Array.range (k + 1)).map fun i => (-1 : ℚ) ^ i * bs[i]! * k.choose i

def bernoulliValues (level : Nat) (coeffs : Array ℚ) : Array ℚ :=
  (Array.range level).map fun i =>
    let x := ((if i = 0 then level else i : Nat) : ℚ) / level
    coeffs.foldl (fun y c => y * x + c) 0

private theorem bernoulliValues_at (k level i : Nat) (hi : i < level) :
    (bernoulliValues level (bernoulliCoeffs k))[i]! =
      Tactic.bernoulliEval k (((if i = 0 then level else i : Nat) : ℚ) / level) := by
  let x := ((if i = 0 then level else i : Nat) : ℚ) / level
  let a (j : Nat) := (-1 : ℚ) ^ j * (Tactic.bernoulliTable (k + 1))[j]! * k.choose j
  have horner (n : Nat) :
      ((Array.range n).map a).foldl (fun y c => y * x + c) 0 =
        ∑ j ∈ Finset.range n, a j * x ^ (n - 1 - j) := by
    induction n with
    | zero => simp [Array.eq_empty_of_size_eq_zero (show (Array.range 0).size = 0 by simp)]
    | succ n ih =>
      rw [Array.range_succ, ← Array.push_eq_append, Array.map_push, Array.foldl_push, ih,
        Finset.sum_mul, Finset.sum_range_succ]
      simp only [Nat.add_one_sub_one, Nat.sub_self, pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [mul_assoc, ← pow_succ, show n - 1 - j + 1 = n - j by omega]
  simpa [bernoulliValues, getElem!_pos, hi, bernoulliCoeffs, Tactic.bernoulliEval, a, x]
    using horner (k + 1)

private def bernoulliFromValues (a : CharData) (k : Nat) (values : Array ℚ) : Poly :=
  Poly.scale ((a.level : ℚ) ^ ((k : ℤ) - 1)) <|
    Poly.sum (fun i => Poly.scale values[i]! (a.value i)) a.level

private theorem bernoulliFromValues_eq (a : CharData) (k : Nat) :
    bernoulliFromValues a k (bernoulliValues a.level (bernoulliCoeffs k)) = bernoulliPoly a k := by
  unfold bernoulliFromValues bernoulliPoly
  apply congrArg (Poly.scale _)
  have sums (n : Nat) (hn : n ≤ a.level) :
      Poly.sum (fun i => Poly.scale (bernoulliValues a.level (bernoulliCoeffs k))[i]!
        (a.value i)) n = Poly.sum (fun i => Poly.scale (Tactic.bernoulliEval k
          (((if i = 0 then a.level else i : Nat) : ℚ) / a.level)) (a.value i)) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Poly.sum, Poly.sum, ih (by omega), bernoulliValues_at _ _ _ (by omega)]
  exact sums _ le_rfl



@[inline] def baseTerms (ctx : FourierContext) (weight : Nat) (a b : Character)
    (d : Nat) : Option (Nat → Option Poly) :=
  if d.gcd a.label.1 != 1 then none else
    let m := ctx.field.order
    let e := m / a.order * a.exponent d
    let scale : ℚ := (d ^ (weight - 1) : Nat)
    some fun h =>
      if h.gcd b.label.1 != 1 then none else
        let root := ctx.roots[(e + m / b.order * b.exponent h) % m]!
        some (Poly.scale scale root)

/-- Accumulate the twisted divisor sums by multiples. Multiplying two
character values just adds their exponents in the common field. -/
def baseCoeffs (ctx : FourierContext) (factor : Factor) (last : Nat) : Column :=
  let m := ctx.field.order
  let a := ctx.tables[factor.alpha]!
  let b := ctx.tables[factor.beta]!
  let alpha := charData m a
  let beta := charData m b
  let constant := factorPoly alpha beta factor.weight 1 0
  let constant := Poly.trim (Poly.reduce ctx.field.lower constant)
  divisorSieve last constant (baseTerms ctx factor.weight a b)

@[expose] def corrected (f : Factor) : Bool :=
  f.weight == 2 && f.alpha == (1, 1) && f.beta == (1, 1)

private def baseRequest (factor : Factor) (last : Nat) : Factor × Nat :=
  ({factor with dilation := 1}, if corrected factor then last else last / factor.dilation)

@[expose] def dilateCoeffs (factor : Factor) (last : Nat) (base : Column) : Column :=
  let t := factor.dilation
  indexWindow (last + 1) fun n =>
    let raised := if n % t == 0 then base[n / t]! else []
    if corrected factor then addVal base[n]! (Poly.scale (-(t : ℚ)) raised) else raised

def factorReference (ctx : FourierContext) (f : Factor) (last : Nat) : Column :=
  if f.weight = 0 then indexWindow (last + 1) fun n => if n = 0 then [1] else []
  else
    let key := baseRequest f last
    dilateCoeffs f last (baseCoeffs ctx key.1 key.2)

def residuePhase (m : Nat) (c : Character) (i : Nat) : Option Nat :=
  if i.gcd c.label.1 != 1 then none else some (m / c.order * c.exponent i)

private def phaseTable (m : Nat) (c : Character) : {f // f = residuePhase m c} :=
  if hz : c.label.1 = 0 then ⟨_, rfl⟩ else
    let table := (Array.range c.label.1).map (residuePhase m c)
    have read (i : Nat) : table[i % c.label.1]! = residuePhase m c i := by
      simp [table, getElem!_pos, Nat.mod_lt _ (Nat.pos_of_ne_zero hz), residuePhase,
        Character.exponent]
    if h : c.label.1 = 1 then
      ⟨fun _ => table[0]!, funext fun i => by simpa only [h, Nat.mod_one] using read i⟩
    else ⟨fun i => table[i % c.label.1]!, funext read⟩

private def cachedTerms (ctx : FourierContext) (weight : Nat) (a b : Nat → Option Nat) (d : Nat) :=
  (a d).map fun e =>
    let scale : ℚ := (d ^ (weight - 1) : Nat)
    fun h => (b h).map fun j => Poly.scale scale ctx.roots[(e + j) % ctx.field.order]!

private theorem cachedTerms_eq (ctx : FourierContext) (w : Nat) (a b : Character) :
    cachedTerms ctx w (residuePhase ctx.field.order a) (residuePhase ctx.field.order b) =
      baseTerms ctx w a b := by
  funext d
  simp only [cachedTerms, residuePhase, baseTerms]
  split
  · rfl
  · apply congrArg some
    funext h
    dsimp only
    split <;> rfl

private inductive MultipleValues where
  | fixed (value : Option Poly)
  | periodic (period : Nat) (values : Array (Option Poly))
  | individual (term : Nat → Option Poly)

private def MultipleValues.read (v : MultipleValues) (h : Nat) : Option Poly :=
  match v with
  | .fixed value => value
  | .periodic period values => values[h % period]!
  | .individual term => term h

/-- Materialize a divisor's scaled roots before its multiples loop. -/
@[noinline] private def prepareMultiples (ctx : FourierContext) (w last period : Nat)
    (a b : Nat → Option Nat) (d : Nat) : Option MultipleValues :=
  (a d).map fun e =>
    let scale : ℚ := (d ^ (w - 1) : Nat)
    let atResidue h := (b h).map fun j => Poly.scale scale ctx.roots[(e+j) % ctx.field.order]!
    if period = 1 then .fixed (atResidue 0)
    else if 0 < period ∧ 2 * period ≤ last / d then
      .periodic period ((Array.range period).map atResidue)
    else .individual atResidue

private def periodicTerms (ctx : FourierContext) (w last period : Nat) (a b : Nat → Option Nat)
    (d : Nat) : Option (Nat → Option Poly) :=
  (prepareMultiples ctx w last period a b d).map MultipleValues.read

private theorem periodicTerms_eq (ctx : FourierContext) (w last : Nat) (a b : Character) :
    periodicTerms ctx w last b.label.1 (residuePhase ctx.field.order a)
      (residuePhase ctx.field.order b) = baseTerms ctx w a b := by
  rw [← cachedTerms_eq]
  have periodic (i : Nat) : residuePhase ctx.field.order b (i % b.label.1) =
      residuePhase ctx.field.order b i := by simp [residuePhase, Character.exponent]
  funext d
  unfold periodicTerms prepareMultiples cachedTerms
  cases residuePhase ctx.field.order a d with
  | none => rfl
  | some e =>
    apply congrArg some
    funext h
    dsimp only
    split
    · next hp =>
      dsimp only [MultipleValues.read]
      rw [show residuePhase ctx.field.order b 0 = residuePhase ctx.field.order b h by
        simpa only [hp, Nat.mod_one] using periodic h]
    · split
      · next hp => simp [MultipleValues.read, getElem!_pos, Nat.mod_lt _ hp.1, periodic]
      · rfl

abbrev BaseTable (ctx : FourierContext) (f : Factor) :=
  SieveTable (Poly.trim (Poly.reduce ctx.field.lower (factorPoly
    (charData ctx.field.order ctx.tables[f.alpha]!) (charData ctx.field.order ctx.tables[f.beta]!)
    f.weight 1 0))) (baseTerms ctx f.weight ctx.tables[f.alpha]! ctx.tables[f.beta]!)

/-- Value and provenance of each reusable computation. All proof fields are erased. -/
structure FourierCache (ctx : FourierContext) where
  phases : Std.DHashMap Label
    (fun l ↦ {f // f = residuePhase ctx.field.order ctx.tables[l]!}) := {}
  weights : Std.DHashMap Nat (fun k ↦ {v // v = bernoulliCoeffs k}) := {}
  bernoulli : Std.DHashMap (Nat × Nat)
    (fun key ↦ {v // v = bernoulliValues key.2 (bernoulliCoeffs key.1)}) := {}
  constants : Std.DHashMap Factor (fun f ↦ {v // v =
    factorPoly (charData ctx.field.order ctx.tables[f.alpha]!)
      (charData ctx.field.order ctx.tables[f.beta]!) f.weight 1 0}) := {}
  bases : Std.DHashMap Factor (BaseTable ctx) := {}
  dilations : Std.DHashMap (Factor × Nat)
    (fun key ↦ {v // v = prepareFactor (factorReference ctx key.1 key.2)}) := {}
  deriving Inhabited

abbrev SearchM (ctx : FourierContext) := StateT (FourierCache ctx) (Except String)

private def phasesFor (ctx : FourierContext) (l : Label) :
    StateM (FourierCache ctx) {f // f = residuePhase ctx.field.order ctx.tables[l]!} := do
  if let some f := (← get).phases.get? l then return f
  let f := phaseTable ctx.field.order ctx.tables[l]!
  modify fun s => {s with phases := s.phases.insert l f}
  return f

private def generalizedBernoulli (ctx : FourierContext) (a : CharData) (k : Nat) :
    StateM (FourierCache ctx) {v // v = bernoulliPoly a k} := do
  let values : {v // v = bernoulliValues a.level (bernoulliCoeffs k)} ←
    match (← get).bernoulli.get? (k, a.level) with
    | some v => pure v
    | none => do
      let coeffs : {v // v = bernoulliCoeffs k} ← match (← get).weights.get? k with
        | some c => pure c
        | none => do
          let c : {v // v = bernoulliCoeffs k} := ⟨bernoulliCoeffs k, rfl⟩
          modify fun s => {s with weights := s.weights.insert k c}
          pure c
      let v : {v // v = bernoulliValues a.level (bernoulliCoeffs k)} :=
        ⟨bernoulliValues a.level coeffs.val, congrArg (bernoulliValues a.level) coeffs.property⟩
      modify fun s => {s with bernoulli := s.bernoulli.insert (k, a.level) v}
      pure v
  return ⟨bernoulliFromValues a k values.val, by rw [values.property, bernoulliFromValues_eq]⟩

private def factorConstant (ctx : FourierContext) (f : Factor) :
    StateM (FourierCache ctx) {v // v = factorPoly (charData ctx.field.order ctx.tables[f.alpha]!)
      (charData ctx.field.order ctx.tables[f.beta]!) f.weight 1 0} := do
  if let some v := (← get).constants.get? f then return v
  let a := charData ctx.field.order ctx.tables[f.alpha]!
  let b := charData ctx.field.order ctx.tables[f.beta]!
  let k := f.weight
  let left : {v // v = if b.level = 1 then Poly.scale (-1 / (2*k)) (bernoulliPoly a k) else []} ←
    if h : b.level = 1 then do
      let v ← generalizedBernoulli ctx a k
      pure ⟨Poly.scale (-1 / (2*k)) v.val, by simp [h, v.property]⟩
    else pure ⟨[], by simp [h]⟩
  let right : {v // v = if k = 1 ∧ a.level = 1 then Poly.scale (-1/2) (bernoulliPoly b 1) else []} ←
    if h : k = 1 ∧ a.level = 1 then do
      let v ← generalizedBernoulli ctx b 1
      pure ⟨Poly.scale (-1/2) v.val, by simp [h, v.property]⟩
    else pure ⟨[], by simp [h]⟩
  let v : {v // v = factorPoly a b k 1 0} :=
    ⟨Poly.add left.val right.val, congrArg₂ Poly.add left.property right.property⟩
  modify fun s => {s with constants := s.constants.insert f v}
  return v

private def factorCoeffs (ctx : FourierContext) (factor : Factor) (last : Nat) :
    StateM (FourierCache ctx) {v // v = prepareFactor (factorReference ctx factor last)} := do
  if let some v := (← get).dilations.get? (factor, last) then return v
  let v : {v // v = prepareFactor (factorReference ctx factor last)} ←
    if h : factor.weight = 0 then
      pure ⟨prepareFactor (indexWindow (last + 1) fun n => if n = 0 then [1] else []),
        by simp only [factorReference, h, ite_true]⟩
    else do
      let key := baseRequest factor last
      let constant ← factorConstant ctx key.1
      let c := Poly.trim (Poly.reduce ctx.field.lower constant.val)
      let a ← phasesFor ctx key.1.alpha
      let b ← phasesFor ctx key.1.beta
      let cached := (← get).bases.get? key.1
      let count := key.2 + 1 - (cached.map (·.values.size)).getD 1
      let terms := periodicTerms ctx key.1.weight count ctx.tables[key.1.beta]!.label.1 a.val b.val
      have teq : terms =
          baseTerms ctx key.1.weight ctx.tables[key.1.alpha]! ctx.tables[key.1.beta]! := by
        dsimp only [terms]; rw [a.property, b.property, periodicTerms_eq]
      have typeEq : SieveTable c terms = BaseTable ctx key.1 := by
        dsimp only [BaseTable, c]; rw [constant.property, teq]
      let old : SieveTable c terms := match cached with
        | none => .start c terms
        | some s => typeEq.symm.mp s
      let grown := old.extend key.2
      let base := grown.read key.2 (old.covers key.2)
      modify fun s => {s with bases := s.bases.insert key.1 (typeEq.mp grown)}
      have base_eq : base.val = baseCoeffs ctx key.1 key.2 := by
        rw [base.property, teq]; dsimp only [c]; rw [constant.property]; rfl
      return ⟨prepareFactor (dilateCoeffs factor last base.val),
        by simpa only [factorReference, ite_eq_right h] using
             congrArg (fun x => prepareFactor (dilateCoeffs factor last x)) base_eq⟩
  modify fun s => {s with dilations := s.dilations.insert (factor, last) v}
  return v

@[expose] def heckeCoeff (k p : Nat) (coeff : Nat → Poly) (n : Nat) : Poly :=
  if p == 1 then coeff n else
    addVal (coeff (p * n))
      (if n % p == 0 then Poly.scale (p ^ (k - 1) : Nat) (coeff (n / p)) else [])

@[expose] def heckeWindow (c : ProductColumn) (last outerPrime : Nat) (product : Nat → Poly) :
    Column :=
  let k := c.factors.left.weight + c.factors.right.weight
  indexWindow (last + 1) (heckeCoeff k outerPrime (heckeCoeff k c.prime product))

def columnReference (ctx : FourierContext) (c : ProductColumn) (last outerPrime : Nat) : Column :=
  let precision := outerPrime * c.prime * last
  heckeWindow c last outerPrime (productDiagonal ctx.field
    (prepareFactor (factorReference ctx c.factors.left precision))
    (prepareFactor (factorReference ctx c.factors.right precision)))

@[simp] theorem columnReference_size (ctx : FourierContext) (c : ProductColumn) (last q : Nat) :
    (columnReference ctx c last q).size = last + 1 := by simp [columnReference, heckeWindow]

private def cachedFourierColumn (ctx : FourierContext) (c : ProductColumn) (last outerPrime : Nat) :
    StateM (FourierCache ctx) {v // v = columnReference ctx c last outerPrime} := do
  let precision := outerPrime * c.prime * last
  let left ← factorCoeffs ctx c.factors.left precision
  let right ← factorCoeffs ctx c.factors.right precision
  let product := prepareProduct ctx.field left.val right.val (precision + 1)
  return ⟨heckeWindow c last outerPrime (product.val.read ctx.field), by
    rw [product.property, left.property, right.property]; rfl⟩

def checkedFourierColumn (ctx : FourierContext) (c : ProductColumn) (last : Nat) (outerPrime := 1) :
    SearchM ctx {v // v = columnReference ctx c last outerPrime} :=
  fun cache => .ok ((cachedFourierColumn ctx c last outerPrime).run cache)

/-- The new cache after reading an ordinary or Hecke column. -/
def cacheAfterColumn (ctx : FourierContext) (c : ProductColumn) (last q : ℕ)
    (cache : FourierCache ctx) : FourierCache ctx :=
  ((cachedFourierColumn ctx c last q).run cache).2

/-- The cached reader always succeeds and its column is independent of the initial cache. -/
theorem checkedFourierColumn_run (ctx : FourierContext) (c : ProductColumn) (last q : ℕ)
    (cache : FourierCache ctx) : (checkedFourierColumn ctx c last q).run cache =
      .ok (⟨columnReference ctx c last q, rfl⟩, cacheAfterColumn ctx c last q cache) := by
  apply congrArg Except.ok
  exact Prod.ext (Subtype.ext ((cachedFourierColumn ctx c last q).run cache).1.property) rfl

/-- Evaluate through the inclusive degree `last`. Only the requested Cauchy diagonals of
potentially long products are evaluated, including for the outer split Hecke operator. -/
def fourierColumn (ctx : FourierContext) (c : ProductColumn) (last : Nat) (outerPrime := 1) :
    SearchM ctx Column :=
  Subtype.val <$> checkedFourierColumn ctx c last outerPrime

end WeightTwoCusps.Eisenstein.CuspBasis.Search
