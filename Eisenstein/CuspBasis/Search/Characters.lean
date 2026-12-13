module

public import Dimension.Character.Arithmetic
public import Eisenstein.CuspBasis.ProductData
public import Eisenstein.CuspBasis.Search.Logarithms
import Init.Data.Nat.PowMod

/-! # Conrey characters for the product search

The pairing uses the least primitive root modulo `p²` at odd primes and the
sign and powers of 5 at the prime 2, following PARI's local generators.
-/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private structure Component (n : Nat) where
  modulus : Nat
  divides : modulus ∣ n
  log : LocalLog modulus

private def localLogs {n p e : Nat} (hp : p.Prime) (hd : p ^ e ∣ n) :
    Except String (List (Component n)) := do
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  if h : p = 2 then
    if he : 2 ≤ e then
      have h4 : 4 ∣ 2^e := pow_dvd_pow 2 he
      have h2 : 2 ^ e ∣ n := h ▸ hd
      let sign : Component n := ⟨4, h4.trans h2, ← localLog 4 3 (by decide) false (by simp)⟩
      if e == 2 then return [sign] else do
        let five ← localLog (2^e) 5 ((by decide : Nat.Coprime 5 2).pow_right _) true (fun _ => h4)
        return [sign, ⟨_, h2, five⟩]
    else return []
  let phi := p * (p - 1)
  let primes := phi.primeFactorsList.eraseDups
  for g in [2:p * p] do
    if hg : g.Coprime p then
      if primes.all (fun l => Nat.powMod g (phi / l) (p * p) != 1) then
        let log ← localLog (p ^ e) g (hg.pow_right _) false (by simp)
        return [⟨_, hd, log⟩]
  throw s!"no Conrey generator found at prime {p}"

/-- Values are exponents at the positive root of the character's own order.
The exponent at a nonunit is ignored. -/
structure Character where
  label : Label
  order : Nat
  exponents : Array Nat
  deriving Inhabited, Repr, DecidableEq

/-- The entire character catalogue at full level consists of this one table. -/
@[expose] def levelOneCharacter : Character := ⟨(1, 1), 1, #[0]⟩

def Character.exponent (c : Character) (n : Nat) : Nat :=
  c.exponents[n % c.label.1]!

def Character.odd (c : Character) : Bool := c.exponent (c.label.1 - 1) != 0

@[expose] def ExponentLaws (N : ℕ) (c : Character) : Prop :=
  c.exponent 1 = 0 ∧ (∀ i : Fin N, c.exponent i.val < c.order) ∧
  ∀ i j : Fin N, i.val.Coprime N → j.val.Coprime N →
    c.exponent (i.val * j.val) % c.order = (c.exponent i.val + c.exponent j.val) % c.order

@[expose] def TargetLaws (N a : ℕ) (c : Character) : Prop :=
  c.label = (N,a) ∧ 0 < c.order ∧ ExponentLaws N c

private structure LocalWeight (n : ℕ) where
  component : Component n
  numerator : ℕ
  denominator : ℕ
  positive : 0 < denominator
  divides : denominator ∣ component.log.order

private def weightAt {n : ℕ} (a : ℕ) (c : Component n) : LocalWeight n :=
  let e := c.log.logs[a % c.modulus]!
  let g := e.gcd c.log.order
  have hd : g ∣ c.log.order := Nat.gcd_dvd_right ..
  ⟨c, e / g, c.log.order / g, Nat.div_pos (Nat.le_of_dvd c.log.positive hd)
    (Nat.gcd_pos_of_pos_right _ c.log.positive), ⟨g, (Nat.div_mul_cancel hd).symm⟩⟩

private def commonOrder {n} (xs : List (LocalWeight n)) :=
  xs.foldr (fun w r => w.denominator.lcm r) 1

private theorem commonOrder_spec {n} (xs : List (LocalWeight n)) :
    0 < commonOrder xs ∧ ∀ w ∈ xs, w.denominator ∣ commonOrder xs := by
  induction xs with
  | nil => simp [commonOrder]
  | cons w ws ih =>
    refine ⟨Nat.lcm_pos w.positive ih.1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.dvd_lcm_left ..
    · exact (ih.2 t ht).trans (Nat.dvd_lcm_right ..)

private structure WeightedLog (n r : ℕ) where
  component : Component n
  scalar : ℕ
  multiple : r ∣ scalar * component.log.order

private def weightedLog {n r} (w : LocalWeight n) (hd : w.denominator ∣ r) : WeightedLog n r :=
  ⟨w.component, w.numerator * (r / w.denominator), by
    obtain ⟨d, he⟩ := w.divides
    refine ⟨w.numerator * d, ?_⟩
    rw [he]
    calc
      _ = w.numerator * ((r / w.denominator) * w.denominator) * d := by ring
      _ = _ := by rw [Nat.div_mul_cancel hd]; ring⟩

private def logSum {n r} (terms : List (WeightedLog n r)) (x : ℕ) : ℕ :=
  (terms.map (fun t => t.scalar * t.component.log.logs[x % t.component.modulus]!)).sum

private theorem logSum_mod {n r} (ts : List (WeightedLog n r)) (x : ℕ) :
    logSum ts (x % n) = logSum ts x := by
  simp [logSum, Nat.mod_mod_of_dvd _ (Component.divides _)]

private theorem logSum_one {n r} (ts : List (WeightedLog n r)) : logSum ts 1 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [logSum, t.component.log.one] using ih

private theorem logSum_mul {n r} (ts : List (WeightedLog n r)) {x y : ℕ}
    (hx : x.Coprime n) (hy : y.Coprime n) :
    logSum ts (x * y) ≡ logSum ts x + logSum ts y [MOD r] := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    let c := t.component
    have e := c.log.mul x y (hx.coprime_dvd_right c.divides) (hy.coprime_dvd_right c.divides)
    have d := ((e.mul_left' t.scalar).of_dvd t.multiple).add ih
    simpa only [logSum, List.map_cons, List.sum_cons, Nat.mul_add,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using d

private def characterTable (n a : Nat) (components : List (Component n)) :
    {c // TargetLaws n a c} :=
  let weights := components.map (weightAt a)
  let r := commonOrder weights
  have hr := commonOrder_spec weights
  let ts := weights.attach.map fun w => weightedLog w.val (hr.2 _ w.property)
  let value x := if x.Coprime n then logSum ts x % r else 0
  let c : Character := ⟨(n, a), r, (Array.range n).map value⟩
  ⟨c, rfl, hr.1, by
    by_cases hn : n = 0
    · subst n
      simp [c, Character.exponent, ExponentLaws]
    have read (x : ℕ) : c.exponent x = value x := by
      simp [c, Character.exponent, value, getElem!_pos, Nat.mod_lt _ (Nat.pos_of_ne_zero hn),
        logSum_mod, Nat.Coprime]
    refine ⟨by simp [read, value, logSum_one], fun i => ?_, fun i j hi hj => ?_⟩
    · rw [read]
      dsimp [value]; split <;> first | exact Nat.mod_lt _ hr.1 | exact hr.1
    · have e := logSum_mul ts hi hj
      change c.exponent (i.val * j.val) % r = (c.exponent i.val + c.exponent j.val) % r
      rw [read, read, read]
      dsimp only [value]
      rw [ite_eq_left (hi.mul_left hj), ite_eq_left hi, ite_eq_left hj, Nat.mod_mod,
        Nat.add_mod_mod, Nat.mod_add_mod]
      exact e
    ⟩

private def characterAt (n : Nat) : Except String ((a : Nat) → {c // TargetLaws n a c}) := do
  if hn : n = 0 then throw "level must be positive" else
    let mut components := []
    for h : p in n.primeFactorsList.eraseDups do
      have hp := (Nat.mem_primeFactorsList hn).mp (List.mem_eraseDups.mp h)
      components := components ++ (← localLogs hp.1 (Nat.ordProj_dvd n p))
    return fun a => characterTable n a components

private def characterLabels (n : Nat) : Array Nat :=
  ((List.range' 1 n).filter (fun a => a.gcd n == 1)).toArray

/-- All characters at a positive modulus in increasing Conrey-label order. -/
def characters (n : Nat) : Except String (Array Character) := do
  let atLabel ← characterAt n
  return (characterLabels n).map fun a => (atLabel a).val

/-- Compute the requested table first. A zero-dimensional query can finish without building
the other tables. A positive-dimensional search reuses the local logarithms and target. -/
private def generalCharacterCatalogue (n a : Nat) :
    Except String (Thunk (Array Character) × Character) := do
  if a == 0 || a > n || a.gcd n != 1 then throw "missing target character"
  let atLabel ← characterAt n
  let target := (atLabel a).val
  return (Thunk.mk fun _ => (characterLabels n).map fun i =>
    if i == a then target else (atLabel i).val, target)

private theorem generalCharacterCatalogue_laws {n a cs c}
    (h : generalCharacterCatalogue n a = .ok (cs, c)) :
    TargetLaws n a c := by
  simp only [generalCharacterCatalogue, bind, Except.bind, pure, Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact (‹(a : ℕ) → {c // TargetLaws n a c}› a).property

theorem levelOneCharacter_laws : TargetLaws 1 1 levelOneCharacter := by
  simp [TargetLaws, ExponentLaws, Character.exponent, levelOneCharacter]

def characterCatalogue (n a : Nat) : Except String (Thunk (Array Character) × Character) :=
  if n = 1 ∧ a = 1 then .ok (Thunk.mk fun _ => #[levelOneCharacter], levelOneCharacter)
  else generalCharacterCatalogue n a

theorem characterCatalogue_laws {n a cs c} (h : characterCatalogue n a = .ok (cs, c)) :
    TargetLaws n a c := by
  unfold characterCatalogue at h
  split at h
  · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    cases h
    exact levelOneCharacter_laws
  · exact generalCharacterCatalogue_laws h

def divisors (n : Nat) : List Nat := n.divisors.sort

private def kernelOnResidues {n : ℕ} [NeZero n] (contains : ZMod n → Bool) (d : ℕ) : Bool :=
  (List.range n).all fun i =>
    if i % d = 1 % d ∧ i.Coprime n then contains i else true

private theorem kernelOnResidues_eq {n : ℕ} [NeZero n] (contains : ZMod n → Bool) (d : ℕ) :
    kernelOnResidues contains d = CharacterDimension.trivialOnReductionKernel contains d := by
  apply Bool.eq_iff_iff.mpr
  simp only [kernelOnResidues, List.all_eq_true, List.mem_range,
    CharacterDimension.trivialOnReductionKernel, decide_eq_true_eq]
  constructor
  · intro h u hu
    have e := h (u : ZMod n).val (ZMod.val_lt _)
    simpa [hu, ZMod.val_coe_unit_coprime] using e
  · intro h i hi
    split
    · next hc =>
      simpa [ZMod.coe_unitOfCoprime] using h (ZMod.unitOfCoprime i hc.2)
        (by simpa [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hi] using hc.1)
    · rfl

/-- Enumerate each kernel on natural residues, then use the project's dimension formula. -/
private def dimensionValue {n : ℕ} [NeZero n] (k : Nat) (contains : ZMod n → Bool) :
    {v // v = CharacterDimension.formula k contains} := by
  unfold CharacterDimension.formula CharacterDimension.cuspTerm
  simp_rw [← kernelOnResidues_eq]
  exact ⟨_, rfl⟩

/-- Use the project's executable Cohen–Oesterlé expression before searching. -/
def dimension (k : Nat) (c : Character) : Except String Nat :=
  let n := c.label.1
  if h : n = 0 then .error "level must be positive" else
    letI : NeZero n := ⟨h⟩
    let d := (dimensionValue (n := n) k (fun x => c.exponent x.val == 0)).val
    if d.den != 1 || d.num < 0 then .error s!"invalid dimension {d}" else .ok d.num.toNat

abbrev Tables := Std.HashMap Label Character

/-- Standalone expansions need only the labels appearing in their factors. Characters at
one modulus share a single set of local logarithms. -/
def tablesForLabels (labels : List Label) : Except String Tables := do
  let mut requested : Std.HashMap Nat (Std.HashSet Nat) := {}
  for (n, a) in labels do requested := requested.insert n ((requested.getD n {}).insert a)
  let mut ts : Tables := {}
  for (n, group) in requested do
    let atLabel ← characterAt n
    for a in group do
      if a != 0 && a ≤ n && a.gcd n == 1 then ts := ts.insert (n, a) (atLabel a).val
  return ts

structure InducedCharacter where
  ambient : Character
  primitive : Label
  deriving Inhabited

/-- A primitive character is nontrivial on the kernel of every proper reduction. -/
@[expose] def PrimitiveKernel (l : Label) (c : Character) : Prop :=
  ∀ d ∈ l.1.properDivisors, ∃ i : Fin l.1, i.val.Coprime l.1 ∧
    i.val % d = 1 % d ∧ c.exponent i.val ≠ 0

instance (l c) : Decidable (PrimitiveKernel l c) := by unfold PrimitiveKernel; infer_instance

structure TableEntry (l : Label) (c : Character) : Prop where
  laws : TargetLaws l.1 l.2 c
  positive : 0 < l.1
  atOne : l.1 = 1 → l.2 = 1

private def allTables (n : Nat) : Except String {ts : Tables //
    ∀ l ∈ ts, TableEntry l ts[l]!} := do
  let mut ts : {ts : Tables // ∀ l ∈ ts, TableEntry l ts[l]!} := ⟨{}, by simp⟩
  for hd : d in divisors n do
    have dvd : d ∈ n.divisors := (Finset.mem_sort _).mp hd
    have hpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp dvd).1
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp dvd).2)
    let atLabel ← characterAt d
    for ha : a in characterLabels d do
      have bounds : 1 ≤ a ∧ a < 1+d := by
        exact (show (1 ≤ a ∧ a < 1+d) ∧ a.gcd d = 1 by simpa [characterLabels] using ha).1
      let c := atLabel a
      let key := (d, a)
      have entry : TableEntry key c.val := ⟨c.property, hpos, by dsimp [key]; omega⟩
      ts := ⟨ts.val.insert key c.val, by
        intro l hl
        by_cases e : key = l
        · subst l; simpa using entry
        · have prev : l ∈ ts.val := by simpa [Std.HashMap.mem_insert, e] using hl
          simpa [Std.HashMap.getElem!_insert, e] using ts.property l prev⟩
  return ts

structure PrimitiveCatalogue where
  tables : Tables
  induced : Array {c : InducedCharacter // TableEntry c.primitive tables[c.primitive]! ∧
    PrimitiveKernel c.primitive tables[c.primitive]!}

@[expose] def levelOneTables : Tables := ({} : Tables).insert (1, 1) levelOneCharacter

@[simp] theorem levelOneTables_read : levelOneTables[(1, 1)]! = levelOneCharacter := by
  simp [levelOneTables]

def levelOnePrimitiveCatalogue : PrimitiveCatalogue :=
  ⟨levelOneTables, #[⟨⟨levelOneCharacter, (1, 1)⟩, by
    simp only [levelOneTables_read]
    exact ⟨⟨levelOneCharacter_laws, by decide, by simp⟩, by simp [PrimitiveKernel]⟩⟩]⟩

/-- Index primitive characters by their order and their exponents on the ambient units.
Reading this index in ambient Conrey order preserves the old product enumeration order. -/
def primitiveCatalogue (n : Nat) (ambient : Array Character) :
    Except String PrimitiveCatalogue := do
  if n = 1 ∧ ambient = #[levelOneCharacter] then return levelOnePrimitiveCatalogue
  let ts ← allTables n
  let units := ambient.map (·.label.2)
  let signature (c : Character) := (c.order, units.map c.exponent)
  let mut primitives : Std.HashMap (Nat × Array Nat)
      {l : Label // TableEntry l ts.val[l]! ∧ PrimitiveKernel l ts.val[l]!} := {}
  for hl : l in ts.val.keys do
    let c := ts.val[l]!
    if hk : PrimitiveKernel l c then
      primitives := primitives.insert (signature c)
        ⟨l, ts.property l (Std.HashMap.mem_keys.mp hl), hk⟩
  let induced ← ambient.mapM fun c => do
    let some l := primitives[signature c]? | throw s!"missing primitive character for {c.label}"
    return (⟨⟨c, l.val⟩, l.property⟩ :
      {v : InducedCharacter // TableEntry v.primitive ts.val[v.primitive]! ∧
        PrimitiveKernel v.primitive ts.val[v.primitive]!})
  return ⟨ts.val, induced⟩

def primitiveCharacters (n : Nat) (ambient : Array Character) :
    Except String (Tables × Array InducedCharacter) := do
  let c ← primitiveCatalogue n ambient
  return (c.tables, c.induced.map Subtype.val)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
