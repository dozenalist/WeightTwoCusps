module

public import Eisenstein.CuspBasis.Search.Metadata
import all Eisenstein.CuspBasis.Search.Characters
import Init.Data.Nat.PowMod

/-! # Enumerate products by their nebentypus and weight parity -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

def Admissible (n k m p : Nat) (ts : Tables) (target : Character) (c : ProductColumn) : Prop :=
  (∀ l ∈ c.labels, LabelLaws m l ts[l]!) ∧ ProductLaws n k m p ts target c

theorem Admissible.translate {n k m p ts target c} (hc : Admissible n k m p ts target c) :
    Admissible n k m p ts target {c with prime := p} :=
  ⟨hc.1, hc.2.1, Or.inr rfl, hc.2.2.2⟩

private def signature (n m : Nat) (e : Nat → Nat) : Array Nat :=
  (Array.range n).map fun i => if i.Coprime n then e i % m else 0

private theorem signature_at {n m e} (u : Fin n) (hu : u.val.Coprime n) :
    (signature n m e)[u.val]! = e u.val % m := by
  simp [signature, getElem!_pos, u.isLt, hu]

private def signParity (c : Character) := if c.exponent (c.label.1 - 1) = 0 then 0 else 1

private def factorPhase (m : Nat) (ts : Tables) (a b : Label) (u : Nat) :=
  commonExponent m ts[b]! u + commonExponent m ts[a]! u

private abbrev Key := Array Nat × Nat

private structure Shape (n m : Nat) (ts : Tables) (key : Key) where
  alpha : Label
  beta : Label
  dilation : Nat
  order : Nat
  alpha_ok : LabelLaws m alpha ts[alpha]!
  beta_ok : LabelLaws m beta ts[beta]!
  positive : 0 < dilation
  level : dilation * (beta.1 * alpha.1) ∣ n
  phase : signature n m (factorPhase m ts alpha beta) = key.1
  sign : (signParity ts[beta]! + signParity ts[alpha]!) % 2 = key.2

private abbrev Shapes (n m : ℕ) (ts : Tables) :=
  Std.DHashMap Key (fun key => Array (Shape n m ts key))

private theorem label_ok {l c m} (h : TableEntry l c) (hp : PrimitiveKernel l c)
    (ho : c.order ∣ m) : LabelLaws m l c :=
  ⟨h.laws.1, h.positive, h.laws.2.1, ho, h.atOne, h.laws.2.2, hp⟩

private theorem divisor_mem {x n : Nat} (hx : x ∈ divisors n) : x ∣ n ∧ 0 < x := by
  have mem : x ∈ n.divisors := (Finset.mem_sort _).mp hx
  exact ⟨(Nat.mem_divisors.mp mem).1, Nat.pos_of_mem_divisors mem⟩

private def catalog (n m : Nat) (cat : PrimitiveCatalogue) : Shapes n m cat.tables := Id.run do
  let ts := cat.tables
  let mut shapes : Shapes n m ts := {}
  for hf : f in divisors n do
    for hg : g in divisors (n / f) do
      let keepF := cat.induced.filter (fun c => c.val.primitive.1 == f)
      let keepG := cat.induced.filter (fun c => c.val.primitive.1 == g)
      for ha : a in keepF do
        for hb : b in keepG do
          let α := a.val.primitive
          let β := b.val.primitive
          let order := ts[α]!.order.lcm ts[β]!.order
          if ho : order ∣ m then
            let key : Key := (signature n m (factorPhase m ts α β),
              (signParity ts[β]! + signParity ts[α]!) % 2)
            let mut group := shapes.getD key #[]
            for ht : t in divisors (n / (f * g)) do
              have af : α.1 = f := by simpa [keepF] using (Array.mem_filter.mp ha).2
              have bg : β.1 = g := by simpa [keepG] using (Array.mem_filter.mp hb).2
              have fg : f * g ∣ n := Nat.mul_dvd_of_dvd_div (divisor_mem hf).1 (divisor_mem hg).1
              group := group.push ⟨α, β, t, order,
                label_ok a.property.1 a.property.2 ((Nat.dvd_lcm_left ..).trans ho),
                label_ok b.property.1 b.property.2 ((Nat.dvd_lcm_right ..).trans ho),
                (divisor_mem ht).2, by rw [af, bg, Nat.mul_comm g f, Nat.mul_comm t];
                                       exact Nat.mul_dvd_of_dvd_div fg (divisor_mem ht).1,
                rfl, rfl⟩
            shapes := shapes.insert key group
  return shapes

private structure Eligible (n m w : Nat) (ts : Tables) (phase : Array Nat) where
  factor : Factor
  weight : factor.weight = w
  valid : FactorLaws n ts factor
  alpha : LabelLaws m factor.alpha ts[factor.alpha]!
  beta : LabelLaws m factor.beta ts[factor.beta]!
  phase_eq : signature n m (factorPhase m ts factor.alpha factor.beta) = phase

private def factors {n m ts} (shapes : Shapes n m ts) (phase : Array Nat) (w : Nat) (hw : 0 < w)
    (tier previous : Nat) (newTier : Bool) : Array (Eligible n m w ts phase) := Id.run do
  let mut result := #[]
  for s in shapes.getD (phase, w % 2) #[] do
    if tier % s.order != 0 || (previous % s.order != 0) != newTier then continue
    if w == 1 && (s.alpha.1 > s.beta.1 || (s.alpha.1 == s.beta.1 && s.alpha.2 > s.beta.2)) then
      continue
    if w == 2 && s.alpha.1 == 1 && s.beta.1 == 1 && s.dilation == 1 then continue
    result := result.push ⟨⟨w, s.alpha, s.beta, s.dilation⟩, rfl,
      ⟨Or.inl hw, s.positive, s.level, by
        simpa only [Nat.ModEq, signParity, s.alpha_ok.1, s.beta_ok.1] using s.sign⟩,
      s.alpha_ok, s.beta_ok, s.phase⟩
  return result

private def complement (n m : Nat) (target : Character) (left : Array Nat) :=
  signature n m fun u => m - left[u]! + commonExponent m target u

private def product {n k m p ts target left w} (hm : 0 < m) (hw : w ≤ k)
    (a : Eligible n m w ts left) (b : Eligible n m (k - w) ts (complement n m target left)) :
    {c // Admissible n k m p ts target c} :=
  ⟨⟨1, a.factor, b.factor⟩, by
    refine ⟨?_, ?_⟩
    · intro l hl
      simp only [ProductColumn.labels, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      exacts [a.alpha, a.beta, b.alpha, b.beta]
    · refine ⟨by dsimp; rw [a.weight, b.weight]; omega, Or.inl rfl, a.valid, b.valid, ?_⟩
      intro u hu
      let x := factorPhase m ts a.factor.alpha a.factor.beta u.val
      let y := factorPhase m ts b.factor.alpha b.factor.beta u.val
      have l : x % m = left[u.val]! := (signature_at u hu).symm.trans
        (congrArg (fun v : Array Nat => v[u.val]!) a.phase_eq)
      have r : y % m = (m - left[u.val]! + commonExponent m target u.val) % m :=
        (signature_at u hu).symm.trans ((congrArg (fun v : Array Nat => v[u.val]!) b.phase_eq).trans
          (signature_at u hu))
      change (x+y) % m = _
      have bound := Nat.mod_lt x hm
      rw [Nat.add_mod, r, ← l, Nat.add_mod_mod, ← Nat.add_assoc,
        show x % m + (m - x % m) = m by omega, Nat.add_mod_left]⟩

/-- Assemble complementary character buckets. The field tiers retain GP's encounter order. -/
def candidates (n k conrey exponent m p : Nat) (hm : 0 < m) (chars : Array Character)
    (cat : PrimitiveCatalogue) (target : Character) (tiers : Array (Nat × Nat)) :
    Array {c // Admissible n k m p cat.tables target c} := Id.run do
  let shapes := catalog n m cat
  let mut terms := #[]
  for (tier, previous) in tiers do
    let groups := if previous == 0 then [(false, false)] else
      [(false, true), (true, false), (true, true)]
    for c in chars do
      if m % c.order != 0 then continue
      let a := c.label.2
      let b := if n == 1 then 1 else conrey * Nat.powMod a (exponent - 1) n % n
      let phase := signature n m (commonExponent m c)
      let other := complement n m target phase
      for hw : w in [1:k / 2 + 1] do
        if (w % 2 == 1) != c.odd || (2 * w == k && a > b) then continue
        have pos : 1 ≤ w := hw.1
        have lim : w < k/2+1 := hw.2.1
        let symmetric := 2 * w == k && a == b
        for (s, t) in groups do
          if symmetric && s && !t then continue
          let left := factors shapes phase w pos tier previous s
          let right := factors shapes other (k - w) (by omega) tier previous t
          for hi : i in [:left.size] do
            let start := if symmetric && s == t then i else 0
            for hj : j in [start:right.size] do
              terms := terms.push (product hm (by omega) left[i] right[j])
  return terms

/-- The exponent table for the primitive trivial character is identically zero. -/
theorem LabelLaws.principal_exponent {m : ℕ} {c : Character}
    (h : LabelLaws m (1, 1) c) (u : ℕ) : c.exponent u = 0 := by
  have hone := h.2.2.2.2.2.1.1
  simpa [Character.exponent, h.1, Nat.mod_one] using hone

def PrimitiveCatalogue.labels (cat : PrimitiveCatalogue) : List Label :=
  cat.induced.toList.map fun c => c.val.primitive

/-- The ordinary column of a single Eisenstein series. -/
def singleColumn (f : Factor) : ProductColumn := ⟨1, f, Factor.unit⟩

/-- A single series passes the product metadata check exactly with its own two-character
phase. The conductor-one right factor contributes zero to the exponent. -/
theorem admissible_singleColumn {n k m p : ℕ} {ts : Tables} {target : Character} {f : Factor}
    (hw : f.weight = k) (hf : FactorLaws n ts f)
    (ha : LabelLaws m f.alpha ts[f.alpha]!) (hb : LabelLaws m f.beta ts[f.beta]!)
    (h1 : LabelLaws m (1, 1) ts[(1, 1)]!)
    (phase : ∀ u : Fin n, u.val.Coprime n →
      commonExponent m ts[f.beta]! u.val + commonExponent m ts[f.alpha]! u.val ≡
        commonExponent m target u.val [MOD m]) :
    Admissible n k m p ts target (singleColumn f) := by
  have z := h1.principal_exponent
  have hunit : FactorLaws n ts Factor.unit := by
    refine ⟨Or.inr rfl, by decide, by simp [Factor.unit], ?_⟩
    simp [Factor.unit, z, Nat.ModEq]
  constructor
  · intro l hl
    simp only [singleColumn, ProductColumn.labels, Factor.unit, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    exacts [ha, hb, h1, h1]
  · refine ⟨by simp [singleColumn, Factor.unit, hw], Or.inl rfl, hf, hunit, ?_⟩
    intro u hu
    simpa [singleColumn, Factor.unit, commonExponent, z] using phase u hu

private def factorShapes (n k : ℕ) (ls : List Label) : List Factor :=
  (divisors n).flatMap fun u => (divisors (n / u)).flatMap fun v =>
    (ls.filter (·.1 == u)).flatMap fun a => (ls.filter (·.1 == v)).flatMap fun b =>
      (divisors (n / (u * v))).map fun t => ⟨k, a, b, t⟩

private instance (n k m p ts target c) : Decidable (Admissible n k m p ts target c) := by
  unfold Admissible
  infer_instance

private def checkedColumns (n k m p : ℕ) (cat : PrimitiveCatalogue) (target : Character)
    (xs : List ProductColumn) :
    Array {c // Admissible n k m p cat.tables target c} :=
  if 3 ≤ k then
    let admissible := Admissible n k m p cat.tables target
    let kept := xs.filter fun c => decide (admissible c)
    (kept.attachWith admissible fun _ h =>
      of_decide_eq_true (List.mem_filter.mp h).2).toArray
  else #[]

private theorem in_divisors {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : a ∈ divisors b :=
  (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨h, hb⟩)

private theorem mem_factorShapes {n k : ℕ} (hn : n ≠ 0) (ls : List Label) (f : Factor) :
    f ∈ factorShapes n k ls ↔ f.weight = k ∧ f.alpha ∈ ls ∧ f.beta ∈ ls ∧
      f.dilation * (f.beta.1 * f.alpha.1) ∣ n := by
  simp only [factorShapes, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨_, hu, _, hv, a, ⟨ha, rfl⟩, b, ⟨hb, rfl⟩, t, ht, rfl⟩
    have ab := Nat.mul_dvd_of_dvd_div (divisor_mem hu).1 (divisor_mem hv).1
    have d := Nat.mul_dvd_of_dvd_div ab (divisor_mem ht).1
    exact ⟨rfl, ha, hb, by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using d⟩
  · obtain ⟨w, a, b, t⟩ := f
    rintro ⟨rfl, ha, hb, h⟩
    have d : (a.1 * b.1) * t ∣ n := by
      simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
    have dab : a.1 * b.1 ∣ n := (dvd_mul_right ..).trans d
    have da : a.1 ∣ n := (dvd_mul_right ..).trans dab
    have div_ne_zero {x : ℕ} (hx : x ∣ n) : n / x ≠ 0 := fun h =>
      hn (by simpa [h] using (Nat.mul_div_cancel' hx).symm)
    exact ⟨a.1, in_divisors hn da, b.1,
      in_divisors (div_ne_zero da) (Nat.dvd_div_of_mul_dvd dab), a, ⟨ha, rfl⟩, b, ⟨hb, rfl⟩,
      t, in_divisors (div_ne_zero dab) (Nat.dvd_div_of_mul_dvd d), rfl⟩

private theorem mem_checkedColumns {n k m p cat target c} (xs : List ProductColumn) :
    c ∈ (checkedColumns n k m p cat target xs).map Subtype.val ↔
      3 ≤ k ∧ Admissible n k m p cat.tables target c ∧ c ∈ xs := by
  by_cases hk : 3 ≤ k
  · simp only [checkedColumns, hk, ite_true, List.map_toArray, List.attachWith_map_subtype_val,
      List.mem_toArray, List.mem_filter, decide_eq_true_eq, true_and, and_comm]
  · simp [checkedColumns, hk]

/-- All single weight-`k` Eisenstein series at the final field tier, ordered by
conductor pair, then primitive labels, then dilation. -/
def singleCandidates (n k m p : ℕ) (cat : PrimitiveCatalogue) (target : Character) :
    Array {c // Admissible n k m p cat.tables target c} :=
  checkedColumns n k m p cat target ((factorShapes n k cat.labels).map singleColumn)

/-- Exact membership in the actual single-series enumeration. Once the two primitive
labels occur in the table, admissibility supplies all conductor and dilation bounds. -/
theorem mem_singleCandidates_iff {n k m p : ℕ} (hn : n ≠ 0) (cat : PrimitiveCatalogue)
    (target : Character) (c : ProductColumn) :
    c ∈ (singleCandidates n k m p cat target).map Subtype.val ↔
      3 ≤ k ∧ Admissible n k m p cat.tables target c ∧
        ∃ f : Factor, c = singleColumn f ∧ f.weight = k ∧
          f.alpha ∈ cat.labels ∧ f.beta ∈ cat.labels := by
  simp only [singleCandidates, mem_checkedColumns, List.mem_map, mem_factorShapes hn]
  constructor
  · rintro ⟨hk, hc, f, ⟨hw, ha, hb, _⟩, rfl⟩
    exact ⟨hk, hc, f, rfl, hw, ha, hb⟩
  · rintro ⟨hk, hc, f, rfl, hw, ha, hb⟩
    exact ⟨hk, hc, f, ⟨hw, ha, hb, hc.2.2.2.1.2.2.1⟩, rfl⟩

/-- In weight one the two character slots are symmetric. In weight two the trivial
pair at dilation one would be the zero corrected series. -/
def CanonicalFactor (f : Factor) : Prop :=
  (f.weight = 1 → f.alpha.1 < f.beta.1 ∨
    (f.alpha.1 = f.beta.1 ∧ f.alpha.2 ≤ f.beta.2)) ∧
  (f.weight = 2 → f.alpha.1 = 1 → f.beta.1 = 1 → f.dilation ≠ 1)

private instance (f) : Decidable (CanonicalFactor f) := by unfold CanonicalFactor; infer_instance

private def ordinaryPairs (n k : ℕ) (ls : List Label) : List ProductColumn :=
  let fs (w : ℕ) := (factorShapes n w ls).filter fun f => decide (CanonicalFactor f)
  ((List.range (k / 2 + 1)).filter (0 < ·)).flatMap fun w =>
    (fs w).flatMap fun a => (fs (k - w)).map fun b => ⟨1, a, b⟩

/-- A full-field enumeration of the ordinary pairs in increasing left weight. -/
def exhaustivePairs (n k m p : ℕ) (cat : PrimitiveCatalogue) (target : Character) :
    Array {c // Admissible n k m p cat.tables target c} :=
  checkedColumns n k m p cat target (ordinaryPairs n k cat.labels)

/-- The final enumeration contains every admissible pair with table labels in the
smaller-weight-first order. Equal-weight factors can occur in either order. -/
theorem mem_exhaustivePairs_iff {n k m p : ℕ} (hn : n ≠ 0) (cat : PrimitiveCatalogue)
    (target : Character) (c : ProductColumn) :
    c ∈ (exhaustivePairs n k m p cat target).map Subtype.val ↔
      3 ≤ k ∧ Admissible n k m p cat.tables target c ∧ c.prime = 1 ∧
        0 < c.factors.left.weight ∧ c.factors.left.weight ≤ c.factors.right.weight ∧
        CanonicalFactor c.factors.left ∧ CanonicalFactor c.factors.right ∧
        ∀ l ∈ c.labels, l ∈ cat.labels := by
  simp only [exhaustivePairs, mem_checkedColumns, ordinaryPairs, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, decide_eq_true_eq, mem_factorShapes hn]
  constructor
  · rintro ⟨hk, hc, w, ⟨hle, hp⟩, a, ⟨⟨ha, haa, hab, _⟩, ca⟩, b, ⟨⟨hb, hba, hbb, _⟩, cb⟩, rfl⟩
    refine ⟨hk, hc, rfl, ha ▸ hp, ?_, ca, cb, ?_⟩
    · change a.weight ≤ b.weight
      omega
    · intro l hl
      simp only [ProductColumn.labels, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      exacts [haa, hab, hba, hbb]
  · obtain ⟨q, a, b⟩ := c
    rintro ⟨hk, hc, rfl, hp, hab, ca, cb, hl⟩
    have hw : a.weight + b.weight = k := hc.2.1
    change a.weight ≤ b.weight at hab
    exact ⟨hk, hc, a.weight, ⟨by omega, hp⟩, a, ⟨⟨rfl, hl _ (by simp [ProductColumn.labels]),
      hl _ (by simp [ProductColumn.labels]), hc.2.2.2.1.2.2.1⟩, ca⟩,
      b, ⟨⟨by omega, hl _ (by simp [ProductColumn.labels]), hl _ (by simp [ProductColumn.labels]),
      hc.2.2.2.2.1.2.2.1⟩, cb⟩, rfl⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
