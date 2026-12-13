module

public import Eisenstein.CuspBasis.Search.Candidates
public import Eisenstein.CuspBasis.Search.PackedConvolution
import all Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.SieveWindow
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Init.Data.Nat.Fold

/-! The single character, field tier and dilation at full level. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

deriving instance DecidableEq for Product, ProductColumn

abbrev LevelOneReader := (c : ProductColumn) → (last q : Nat) →
  {v // v = columnReference (.ofOrder 1 levelOneTables) c last q}

/-- Replace a single query by its verified answer. The sparse solver sees literal
columns, while each Fourier calculation is checked just once. -/
def rememberColumn (rest : LevelOneReader) (key : ProductColumn) (n p : ℕ) (v : Column)
    (eq : v = columnReference (.ofOrder 1 levelOneTables) key n p) : LevelOneReader :=
  fun c l q => if h : c = key ∧ l = n ∧ q = p then
    ⟨v, by simpa only [h.1, h.2.1, h.2.2] using eq⟩
  else rest c l q

def principalFactor (w : ℕ) : Factor := ⟨w, (1, 1), (1, 1), 1⟩

private theorem principalLabel : LabelLaws 1 (1, 1) levelOneTables[(1, 1)]! := by
  rw [levelOneTables_read]
  exact ⟨rfl, by decide, by decide, dvd_refl _, fun _ => rfl, levelOneCharacter_laws.2.2,
    by simp⟩

private theorem principalFactor_laws {w : ℕ} (hw : 0 < w) (he : w % 2 = 0) :
    FactorLaws 1 levelOneTables (principalFactor w) := by
  simp [FactorLaws, principalFactor, levelOneCharacter, Character.exponent, Nat.ModEq, hw, he]

/-- The ordinary candidates in the encounter order of the single character bucket.
Weight two at dilation one is excluded by the corrected-factor convention. -/
def levelOneCandidates (k : ℕ) :
    Array {c // Admissible 1 k 1 2 levelOneTables levelOneCharacter c} :=
  (columnIndices (k / 2 + 1)).filterMap fun w =>
    if h : 4 ≤ w ∧ w ≤ k / 2 ∧ w % 2 = 0 ∧ (k - w) % 2 = 0 then
      some ⟨⟨1, principalFactor w, principalFactor (k - w)⟩, by
        constructor
        · intro l hl
          have : l = (1, 1) := by simpa [ProductColumn.labels, principalFactor] using hl
          exact this ▸ principalLabel
        · exact ⟨by dsimp [principalFactor]; omega, Or.inl rfl,
            principalFactor_laws (by omega) h.2.2.1, principalFactor_laws (by omega) h.2.2.2,
            fun _ _ => Nat.modEq_one⟩⟩
    else none

/-- At full level the only individual Eisenstein column has even weight at least four. -/
def levelOneSingles (k : ℕ) :
    Array {c // Admissible 1 k 1 2 levelOneTables levelOneCharacter c} :=
  if h : 3 ≤ k ∧ k % 2 = 0 then
    #[⟨⟨1, principalFactor k, Factor.unit⟩, by
      constructor
      · intro l hl
        have : l = (1, 1) := by simpa [ProductColumn.labels, principalFactor, Factor.unit] using hl
        exact this ▸ principalLabel
      · refine ⟨by simp [principalFactor, Factor.unit], Or.inl rfl,
          principalFactor_laws (by omega) h.2, ?_, fun _ _ => Nat.modEq_one⟩
        change FactorLaws 1 levelOneTables Factor.unit
        exact ⟨Or.inr rfl, by decide, by decide, by
          simp [Factor.unit, levelOneCharacter, Character.exponent, Nat.ModEq]⟩⟩]
  else #[]

abbrev BernoulliReader := (w : ℕ) → {v : ℚ // v = bernoulli' w}

def readBernoulli (w : ℕ) : {v : ℚ // v = bernoulli' w} :=
  ⟨_, (Tactic.bernoulli'_lookup w).symm⟩

/-- One checked table supplies every factor constant used by a replay. -/
def tableBernoulli (n : ℕ) (bs : Array ℚ) (eq : Tactic.bernoulliTable n = bs) : BernoulliReader :=
  fun w => if hw : w < n then
    ⟨bs[w]!, by rw [← eq, Tactic.bernoulliTable_correct n w hw]⟩
  else readBernoulli w

def bernoulliSum (bs : Array ℚ) (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | j + 1 => bernoulliSum bs n j + (Nat.fast_choose n j : ℚ) / (n - j + 1) * bs[j]!

private theorem bernoulliSum_eq (bs : Array ℚ) (n j : ℕ) :
    bernoulliSum bs n j = ∑ i ∈ Finset.range j, (n.choose i : ℚ) / (n - i + 1) * bs[i]! := by
  induction j with
  | zero => simp [bernoulliSum]
  | succ j ih => rw [bernoulliSum, ih, Finset.sum_range_succ, Nat.choose_eq_fast_choose]

/-- Check the triangular Bernoulli recurrence against previously supplied entries.
The kernel never has to regenerate a preceding table when checking a later row. -/
def bernoulliCheck (bs : Array ℚ) : Bool :=
  (List.range bs.size).all fun n => bs[n]! == 1 - bernoulliSum bs n n

def verifiedBernoulli (bs : Array ℚ) (ok : bernoulliCheck bs = true) : BernoulliReader :=
  fun w => if hw : w < bs.size then ⟨bs[w]!, by
    have step := List.all_eq_true.mp ok
    induction w using Nat.strong_induction_on with
    | h w ih =>
      have eq := beq_iff_eq.mp (step w (List.mem_range.mpr hw))
      rw [eq, bernoulliSum_eq, bernoulli'_def]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)
        ((Finset.mem_range.mp hi).trans hw)]⟩
  else readBernoulli w

abbrev fullLevelContext := FourierContext.ofOrder 1 levelOneTables

private theorem roots_one : fullLevelContext.roots = #[[1]] := by
  change ((ValueField.ofOrder 1).rootPowers 1).1 = _
  rw [ValueField.rootPowers, Nat.fold_succ, Nat.fold_zero]
  rfl

private theorem bernoulli_one (w : ℕ) :
    bernoulliPoly (charData 1 levelOneCharacter) w = Poly.scale (bernoulli' w) [1] := by
  simp [bernoulliPoly, charData, levelOneCharacter, CharData.value, charPoly, Poly.sum,
    Poly.add, Poly.scale, Tactic.bernoulliEval_eq, Polynomial.bernoulli_eval_one, List.getD]

private def principalSeries (b : ℚ) (w p : ℕ) : Column :=
  let c := Poly.scale (-1 / (2 * w)) (Poly.scale b [1])
  divisorSieve p (Poly.trim (Poly.reduce (ValueField.ofOrder 1).lower c))
    (fun d => some fun _ => some (Poly.scale ((d ^ (w - 1) : ℕ) : ℚ) [1]))

/-- The positive divisors in a bounded initial interval, in descending order. -/
def smallDivisors (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => if j+1 ∣ n then (j+1) :: smallDivisors n j else smallDivisors n j

abbrev DivisorReader := (n : ℕ) → {ds // ds = smallDivisors n n}

def divisorTable (p : ℕ) := ((List.range (p+1)).map (fun n => smallDivisors n n)).toArray

def tableDivisors (p : ℕ) (ds : Array (List ℕ)) (eq : divisorTable p = ds) : DivisorReader :=
  fun n => if h : n ≤ p then ⟨ds[n]!, by
    rw [← eq]; simp [divisorTable, getElem!_pos, show n < p+1 by omega]⟩
  else ⟨_, rfl⟩

def natPoly (n : ℕ) : Poly := if n = 0 then [] else [n]

private def sigmaTerms (w : ℕ) : DivisorTerms :=
  fun d => some fun _ => some (Poly.scale ((d ^ (w - 1) : ℕ) : ℚ) [1])

private theorem add_power (a b : ℕ) (hb : 0 < b) :
    addVal (natPoly a) (Poly.scale (b : ℚ) [1]) = natPoly (b + a) := by
  by_cases h : a = 0
  · simp [h, natPoly, addVal, Poly.scale, Poly.add, Poly.trim, hb.ne']
  · have both : (a : ℚ) + b ≠ 0 := by positivity
    simp [natPoly, addVal, Poly.scale, Poly.add, Poly.trim, h, hb.ne', both, add_comm]

private theorem power_coefficient (w i j : ℕ) (hi : i ≠ 0) :
    coefficient (sigmaTerms w) i [] j =
      natPoly (((smallDivisors i j).map (· ^ (w-1))).sum) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [coefficient, Nat.fold_succ]
    change (if i ≠ 0 ∧ j+1 ∣ i then
      addVal (coefficient (sigmaTerms w) i [] j) (Poly.scale (((j+1) ^ (w-1) : ℕ) : ℚ) [1])
      else coefficient (sigmaTerms w) i [] j) = _
    by_cases hd : j+1 ∣ i
    · rw [ite_eq_left ⟨hi, hd⟩, smallDivisors, ite_eq_left hd, List.map_cons, List.sum_cons, ih]
      exact add_power _ _ (pow_pos (Nat.succ_pos j) _)
    · rw [ite_eq_right (fun h => hd h.2), smallDivisors, ite_eq_right hd]
      exact ih

def principalValues (ds : DivisorReader) (b : ℚ) (w p : ℕ) : Column :=
  let c := Poly.scale (-1 / (2 * w)) (Poly.scale b [1])
  indexWindow (p+1) fun n =>
    if n = 0 then Poly.trim (Poly.reduce (ValueField.ofOrder 1).lower c)
    else natPoly (((ds n).val.map (· ^ (w-1))).sum)

private theorem principalValues_eq (ds : DivisorReader) (b : ℚ) (w p : ℕ) :
    principalValues ds b w p = principalSeries b w p := by
  let c := Poly.trim (Poly.reduce (ValueField.ofOrder 1).lower
    (Poly.scale (-1 / (2 * w)) (Poly.scale b [1])))
  obtain ⟨len, values⟩ := reference_entry c (sigmaTerms w) p
  change _ = divisorSieve p c (sigmaTerms w)
  apply Array.ext
  · simp [principalValues, len]
  · intro i hi hj
    have bound : i ≤ p := by simpa only [len, Nat.lt_succ_iff] using hj
    rw [← getElem!_pos (divisorSieve p c (sigmaTerms w)) i hj, values i bound]
    by_cases z : i = 0
    · simp [principalValues, sieveEntry, z, c]
    · have read (j : ℕ) : (ds j).val = smallDivisors j j := (ds j).property
      simp [principalValues, Array.getElem_range, sieveEntry, z, read,
        power_coefficient _ _ _ z]

def levelOneFactorWith (ds : DivisorReader) (bern : BernoulliReader) (f : Factor) (p : ℕ) :
    {v // v = factorReference (.ofOrder 1 levelOneTables) f p} :=
  if h : f.alpha = (1, 1) ∧ f.beta = (1, 1) ∧ f.dilation = 1 ∧ 2 < f.weight then
    ⟨principalValues ds (bern f.weight).val f.weight p, by
      have hz : f.weight ≠ 0 := by omega
      have hw : f.weight ≠ 2 := by omega
      have hw' : f.weight ≠ 1 := by omega
      let v := principalValues ds (bern f.weight).val f.weight p
      have len : v.size = p+1 := by simp [v, principalValues]
      have dil : dilateCoeffs f p v = v := by
        apply Array.ext
        · simp [dilateCoeffs, len]
        · intro i hi hj
          simp [dilateCoeffs, h.2.2.1, corrected, hw, getElem!_pos, hj, Array.getElem_range,
            Nat.mod_one]
      change v = _
      rw [← dil]
      dsimp only [v]
      have ho : fullLevelContext.field.order = 1 := rfl
      have terms : baseTerms fullLevelContext f.weight levelOneCharacter levelOneCharacter =
          (fun d => some fun _ => some (Poly.scale ((d ^ (f.weight - 1) : ℕ) : ℚ) [1])) := by
        funext d
        simp [baseTerms, ho, roots_one, levelOneCharacter, Character.exponent]
      have ht : fullLevelContext.tables[(1, 1)]! = levelOneCharacter := levelOneTables_read
      have hl : (charData 1 levelOneCharacter).level = 1 := rfl
      have field : fullLevelContext.field = ValueField.ofOrder 1 := rfl
      have order : (ValueField.ofOrder 1).order = 1 := rfl
      have add_nil (x : Poly) : x.add [] = x := by cases x <;> rfl
      simp [factorReference, baseRequest, corrected, baseCoeffs, h.1, h.2.1, h.2.2.1,
        hz, hw, hw', ht, terms, order, factorPoly, hl, bernoulli_one, principalValues_eq,
        principalSeries,
        (bern f.weight).property, field, add_nil]⟩
  else ⟨_, rfl⟩

def levelOneFactor := levelOneFactorWith (fun _ => ⟨_, rfl⟩)

/-- Stage the integer multiplication once before extracting a window of digits. -/
def levelOnePlannedColumn (c : ProductColumn) (last q : ℕ) (a b : List IntegerChannel)
    (ha : a = prepareFactor (factorReference (.ofOrder 1 levelOneTables) c.factors.left
      (q * c.prime * last)))
    (hb : b = prepareFactor (factorReference (.ofOrder 1 levelOneTables) c.factors.right
      (q * c.prime * last)))
    (plan : ProductPlan)
    (hp : (prepareProduct (ValueField.ofOrder 1) a b (q * c.prime * last + 1)).val = plan) :
    {v // v = columnReference (.ofOrder 1 levelOneTables) c last q} :=
  ⟨heckeWindow c last q (plan.read (ValueField.ofOrder 1)), by
    rw [← hp, (prepareProduct (ValueField.ofOrder 1) a b _).property, ha, hb]
    rfl⟩

/-- A product can consume previously checked factor tables. -/
def levelOneProduct (c : ProductColumn) (last q : ℕ) (a b : Column)
    (ha : a = factorReference (.ofOrder 1 levelOneTables) c.factors.left (q * c.prime * last))
    (hb : b = factorReference (.ofOrder 1 levelOneTables) c.factors.right (q * c.prime * last)) :
    {v // v = columnReference (.ofOrder 1 levelOneTables) c last q} :=
  let plan := prepareProduct fullLevelContext.field (prepareFactor a) (prepareFactor b)
    (q * c.prime * last + 1)
  ⟨heckeWindow c last q (plan.val.read fullLevelContext.field), by rw [plan.property, ha, hb]; rfl⟩

/-- The same reference column evaluated over the rationals, sharing certified Bernoulli numbers. -/
def levelOneColumnWith (bern : BernoulliReader) (c : ProductColumn) (last q : ℕ) :
    {v // v = columnReference (.ofOrder 1 levelOneTables) c last q} :=
  let p := q * c.prime * last
  let a := levelOneFactor bern c.factors.left p
  let b := levelOneFactor bern c.factors.right p
  levelOneProduct c last q a.val b.val a.property b.property

/-- At full level each factor has weight at least four. Partial application shares
one Bernoulli table across candidate selection and the requested expansion. -/
def levelOneColumnFor (k : ℕ) : LevelOneReader :=
  let n := k - 3
  let bs := Tactic.bernoulliTable n
  levelOneColumnWith (tableBernoulli n bs rfl)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
