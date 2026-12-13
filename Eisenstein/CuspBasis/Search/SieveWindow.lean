module

public import Eisenstein.CuspBasis.Search.LinearAlgebra
import all Init.Data.Nat.Fold

/-! # Extending a divisor-sum sieve without revisiting its existing coefficients -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

abbrev DivisorTerms := Nat → Option (Nat → Option Poly)

@[inline] private def multiplesFrom (d skip count : Nat) (term : Nat → Option Poly)
    (v : Column) : Column :=
  count.fold (fun j _ xs =>
    let h := j + 1 + skip
    match term h with
    | none => xs
    | some y => xs.modify (d * h) (addVal · y)) v

@[inline] def addMultiples (d count : Nat) (term : Nat → Option Poly) (v : Column) : Column :=
  multiplesFrom d 0 count term v

@[inline] def divisorSieve (last : Nat) (constant : Poly) (terms : DivisorTerms) : Column :=
  last.fold (fun j _ xs =>
    match terms (j + 1) with
    | none => xs
    | some term => addMultiples (j + 1) (last / (j + 1)) term xs)
    ((Array.replicate (last + 1) []).set! 0 constant)

private theorem multiples_size (d s count : ℕ) (t : ℕ → Option Poly) (v : Column) :
    (multiplesFrom d s count t v).size = v.size := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [multiplesFrom, Nat.fold_succ]
    cases e : t (n + 1 + s) <;> simpa [multiplesFrom, e] using ih

private def addOption (x : Poly) (y : Option Poly) := y.elim x (addVal x)

private theorem multiples_read (d s count : ℕ) (hd : 0 < d) (t : ℕ → Option Poly)
    (v : Column) (i : ℕ) (hi : i < v.size) :
    (multiplesFrom d s count t v)[i]! =
      if d ∣ i ∧ s < i / d ∧ i / d ≤ s + count then addOption v[i]! (t (i / d)) else v[i]! := by
  induction count with
  | zero => simp [multiplesFrom, show ¬(d ∣ i ∧ s < i/d ∧ i/d ≤ s) by omega]
  | succ n ih =>
    let xs := multiplesFrom d s n t v
    have hix : i < xs.size := by simpa [xs, multiples_size] using hi
    change (match t (n+1+s) with
      | none => xs | some y => xs.modify (d*(n+1+s)) (addVal · y))[i]! = _
    by_cases hit : d*(n+1+s) = i
    · have div : i/d = n+1+s := by rw [← hit, Nat.mul_div_cancel_left _ hd]
      have dvd : d ∣ i := ⟨_, hit.symm⟩
      have old : xs[i]! = v[i]! := by simpa [div, show ¬ n+1+s ≤ s+n by omega] using ih
      simp only [div, dvd, show s < n + 1 + s by omega, show n + 1 + s ≤ s + (n + 1) by omega,
        and_self, ite_true]
      cases e : t (n+1+s) with
      | none => exact old
      | some y =>
        rw [getElem!_pos _ i (by simpa using hix), Array.getElem_modify, ite_eq_left hit]
        simpa [addOption, getElem!_pos, hix] using congrArg (addVal · y) old
    · have cond : (d ∣ i ∧ s < i/d ∧ i/d ≤ s+(n+1)) ↔ (d ∣ i ∧ s < i/d ∧ i/d ≤ s+n) := by
        constructor
        · rintro ⟨dvd, a, b⟩
          have ne : i/d ≠ n+1+s := fun e => hit (e ▸ Nat.mul_div_cancel' dvd)
          exact ⟨dvd, a, by omega⟩
        · omega
      rw [if_congr cond rfl rfl, ← ih]
      cases t (n+1+s) with
      | none => rfl
      | some y => simp [getElem!_pos, Array.getElem_modify, hit, xs, multiples_size, hi]

private def addWindow (terms : DivisorTerms) (d skip count : Nat) (xs : Column) : Column :=
  if count = 0 then xs else
    match terms d with
    | none => xs
    | some t => multiplesFrom d skip count t xs

private theorem addWindow_eq (ts d s n xs) : addWindow ts d s n xs =
    match ts d with | none => xs | some t => multiplesFrom d s n t xs := by
  cases n <;> cases h : ts d <;> simp [addWindow, h, multiplesFrom]

private def steps (first last count : Nat) (terms : DivisorTerms) (v : Column) : Column :=
  count.fold (fun j _ xs =>
    let d := j + 1
    let skip := (first - 1) / d
    addWindow terms d skip (last / d - skip) xs) v

private def coefficient (terms : DivisorTerms) (i : Nat) (x : Poly) (count : Nat) : Poly :=
  count.fold (fun j _ acc => if i ≠ 0 ∧ j+1 ∣ i then
    addOption acc ((terms (j+1)).bind (· (i/(j+1)))) else acc) x

private theorem steps_spec (first last : ℕ) (hp : 0 < first) (terms : DivisorTerms) (v : Column)
    (len : v.size = last + 1) (count : ℕ) :
    (steps first last count terms v).size = last + 1 ∧
      ∀ i ≤ last, (steps first last count terms v)[i]! =
        if i < first then v[i]! else coefficient terms i v[i]! count := by
  induction count with
  | zero => exact ⟨len, by simp [steps, coefficient]⟩
  | succ n ih =>
    let xs := steps first last n terms v
    let d := n+1
    have hd : 0 < d := Nat.succ_pos _
    rw [steps, Nat.fold_succ]
    dsimp only
    rw [addWindow_eq]
    change (match terms d with | none => xs | some t => multiplesFrom d _ _ t xs).size = _ ∧ _
    refine ⟨by cases terms d <;> simpa only [multiples_size] using ih.1, fun i hi => ?_⟩
    have old := ih.2 i hi
    have lt : i < xs.size := by dsimp [xs]; rw [ih.1]; omega
    have skip : d ∣ i → ((first-1)/d < i/d ↔ first ≤ i) := by
      intro dv
      rw [Nat.div_lt_iff_lt_mul hd, Nat.div_mul_cancel dv]; omega
    have cap : i/d ≤ last/d := Nat.div_le_div_right hi
    rw [coefficient, Nat.fold_succ]
    cases e : terms d with
    | none =>
      change xs[i]! = _
      simpa [d, addOption, show terms (n+1) = none from e, coefficient] using old
    | some t =>
      change (multiplesFrom d _ _ t xs)[i]! = _
      rw [multiples_read _ _ _ hd _ _ _ lt]
      have cond : (d ∣ i ∧ (first-1)/d < i/d ∧ i/d ≤ (first-1)/d + (last/d - (first-1)/d)) ↔
          d ∣ i ∧ first ≤ i := by
        constructor
        · exact fun h => ⟨h.1, (skip h.1).mp h.2.1⟩
        · exact fun h => ⟨h.1, (skip h.1).mpr h.2, by omega⟩
      rw [if_congr cond rfl rfl, show xs[i]! = _ from old]
      by_cases low : i < first
      · simp [low, Nat.not_le_of_lt low]
      · have nz : i ≠ 0 := by omega
        by_cases dv : n + 1 ∣ i
        · simp [d, coefficient, low, Nat.le_of_not_lt low, nz, dv,
            show terms (n + 1) = some t from e]
        · simp [d, coefficient, low, Nat.le_of_not_lt low, nz, dv]

private theorem stable (terms : DivisorTerms) (i : ℕ) (x : Poly) {n : ℕ} (hi : i ≤ n) :
    coefficient terms i x n = coefficient terms i x i := by
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n le ih =>
    have no : ¬(i ≠ 0 ∧ n+1 ∣ i) := fun h => by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h.1) h.2; omega
    simpa only [coefficient, Nat.fold_succ, ite_eq_right no] using ih

def sieveEntry (terms : DivisorTerms) (c : Poly) (i : Nat) :=
  if i = 0 then c else coefficient terms i [] i

private theorem reference_entry (c : Poly) (ts : DivisorTerms) (last : ℕ) :
    (divisorSieve last c ts).size = last + 1 ∧
      ∀ i ≤ last, (divisorSieve last c ts)[i]! = sieveEntry ts c i := by
  let v := (Array.replicate (last+1) ([] : Poly)).set! 0 c
  have e : divisorSieve last c ts = steps 1 last last ts v := by
    simp [divisorSieve, steps, addMultiples, addWindow_eq, v]
  rw [e]
  obtain ⟨size, values⟩ := steps_spec 1 last (by decide) ts v (by simp [v]) last
  refine ⟨size, fun i hi => ?_⟩
  rw [values i hi]
  by_cases z : i = 0 <;> simp [sieveEntry, v, getElem!_pos, show i < last+1 by omega, z,
    show i < 1 ↔ i = 0 by omega, eq_comm, stable ts i _ hi]

/-- The longest available prefix of one undilated factor. -/
structure SieveTable (c : Poly) (ts : DivisorTerms) where
  values : Column
  positive : 0 < values.size
  correct : ∀ i < values.size, values[i]! = sieveEntry ts c i

def SieveTable.start (c ts) : SieveTable c ts :=
  ⟨#[c], by simp, fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    rfl⟩

def SieveTable.extend {c ts} (s : SieveTable c ts) (last : Nat) : SieveTable c ts :=
  if h : last < s.values.size then s else
    let first := s.values.size
    let initial := s.values ++ Array.replicate (last+1-first) ([] : Poly)
    have len : initial.size = last+1 := by simp [initial, first]; omega
    let grown := steps first last last ts initial
    have spec := steps_spec first last s.positive ts initial len last
    ⟨grown, by rw [show grown.size = _ from spec.1]; omega, fun i hi => by
      have bound : i ≤ last := by rw [show grown.size = _ from spec.1] at hi; omega
      rw [show grown[i]! = _ from spec.2 i bound]
      by_cases low : i < first
      · simpa [low, initial, getElem!_pos, len, first, show i < last + 1 by omega] using
          s.correct i low
      · have pos := s.positive
        have nz : i ≠ 0 := by dsimp [first] at low; omega
        have inBounds : i < initial.size := len ▸ (by omega)
        have empty : initial[i]! = [] := by
          rw [getElem!_pos initial i inBounds]
          simp [initial, Array.getElem_append_right, show s.values.size ≤ i by omega]
        simp [low, empty, sieveEntry, nz, stable ts i _ bound]⟩

theorem SieveTable.covers {c ts} (s : SieveTable c ts) (last : ℕ) :
    last < (s.extend last).values.size := by
  unfold extend
  split
  · assumption
  · dsimp only
    rw [(steps_spec _ _ s.positive _ _ (by simp; omega) last).1]
    omega

def SieveTable.read {c ts} (s : SieveTable c ts) (last : ℕ) (h : last < s.values.size) :
    {v // v = divisorSieve last c ts} :=
  ⟨s.values.extract 0 (last+1), by
    obtain ⟨len, vals⟩ := reference_entry c ts last
    apply Array.ext
    · simp [len, show last+1 ≤ s.values.size by omega]
    · intro i hi hj
      have bound : i ≤ last := by omega
      have lt : i < s.values.size := by omega
      simpa [getElem!_pos, hi, hj, lt] using (s.correct i lt).trans (vals i bound).symm⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
