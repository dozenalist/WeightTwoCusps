module

public import Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Characters
import Init.Data.List.Scan.Lemmas

/-! The last field tier contains every character used in the search. -/

public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Every ambient character supplied by the executable has positive order. -/
theorem lookupTarget_orders_pos {N a cs target} (h : lookupTarget N a = .ok (cs, target)) :
    ∀ c ∈ cs.get, 0 < c.order := by
  unfold lookupTarget characterCatalogue at h
  split at h
  · cases h
    change ∀ c ∈ #[levelOneCharacter], 0 < c.order
    simp [levelOneCharacter]
  · simp only [generalCharacterCatalogue, bind, Except.bind, pure, Except.pure] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    intro c hc
    obtain ⟨i, _, rfl⟩ := Array.mem_map.mp hc
    split <;> exact (‹(j : ℕ) → {d // TargetLaws N j d}› _).property.2.1

private theorem lcm_fold (cs : List Character) (a : ℕ) (ha : 0 < a)
    (hc : ∀ c ∈ cs, 0 < c.order) :
    let z := cs.foldl (fun m c => m.lcm c.order) a
    0 < z ∧ a ∣ z ∧ ∀ c ∈ cs, c.order ∣ z := by
  induction cs generalizing a with
  | nil => simp [ha]
  | cons c cs ih =>
    have h := ih (a.lcm c.order) (Nat.lcm_pos ha (hc c (by simp)))
      (fun t ht => hc t (List.mem_cons_of_mem _ ht))
    refine ⟨h.1, (Nat.dvd_lcm_left ..).trans h.2.1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (Nat.dvd_lcm_right ..).trans h.2.1
    · exact h.2.2 t ht

/-- The widening loop visits its advertised full exponent. In particular every
character order divides the order supplied to the final candidate catalogue. -/
theorem fieldOrders_contains_exponent (chars : Array Character) {r : ℕ} (hr : 0 < r)
    (hc : ∀ c ∈ chars, 0 < c.order) :
    ∃ m ∈ (fieldOrders chars r hr).2, m.val = (fieldOrders chars r hr).1 ∧
      ∀ c ∈ chars, c.order ∣ m.val := by
  let z := chars.foldl (fun m c => m.lcm c.order) r
  have hz : 0 < z ∧ r ∣ z ∧ ∀ c ∈ chars, c.order ∣ z := by
    simpa [z] using lcm_fold chars.toList r hr (by simpa using hc)
  let a := z.gcd (Nat.lcm 2 r)
  have da : a ∣ z := Nat.gcd_dvd_left ..
  have ha : 0 < a := Nat.gcd_pos_of_pos_left _ hz.1
  let ps := (z / a).primeFactorsList
  let first : {m : ℕ // 0 < m ∧ r ∣ m} :=
    ⟨a, ha, Nat.dvd_gcd hz.2.1 (Nat.dvd_lcm_right ..)⟩
  let step (m : {m : ℕ // 0 < m ∧ r ∣ m}) (p : {p // p ∈ ps}) :
      {m : ℕ // 0 < m ∧ r ∣ m} :=
    ⟨m.val * p.val, Nat.mul_pos m.property.1 (Nat.prime_of_mem_primeFactorsList p.property).pos,
      m.property.2.trans (dvd_mul_right ..)⟩
  have prod (xs : List {p // p ∈ ps}) (m) :
      (xs.foldl step m).val = m.val * (xs.map Subtype.val).prod := by
    induction xs generalizing m with
    | nil => simp
    | cons p xs ih => simp [step, ih, Nat.mul_assoc]
  let last := ps.attach.foldl step first
  have hl : last.val = z := by
    rw [show last.val = _ from prod ps.attach first, List.attach_map_subtype_val]
    change a * (z / a).primeFactorsList.prod = z
    rw [Nat.prod_primeFactorsList]
    · exact Nat.mul_div_cancel' da
    · exact (Nat.div_pos (Nat.le_of_dvd hz.1 da) ha).ne'
  refine ⟨last, ?_, hl, hl ▸ hz.2.2⟩
  change last ∈ ps.attach.scanl step first
  exact List.mem_of_getLast? List.getLast?_scanl

/-- Applied to the actual positive-order tables produced by target lookup. -/
theorem lookupTarget_full_field {N a cs target}
    (h : lookupTarget N a = .ok (cs, target)) :
    let tiers := fieldOrders cs.get target.order (lookupTarget_laws h).2.1
    ∃ m ∈ tiers.2, m.val = tiers.1 ∧ ∀ c ∈ cs.get, c.order ∣ m.val :=
  fieldOrders_contains_exponent cs.get (lookupTarget_laws h).2.1 (lookupTarget_orders_pos h)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
