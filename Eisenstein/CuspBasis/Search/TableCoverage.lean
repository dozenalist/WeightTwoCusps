module

public import Eisenstein.CuspBasis.Search.LocalLogCoverage
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.LocalLogCoverage
import Std.Data.HashMap.Lemmas

/-! The executable table builder includes every valid label at every divisor. -/

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private abbrev ValidTables := {ts : Tables // ∀ l ∈ ts, TableEntry l ts[l]!}

/-- Track the keys inserted by a nested traversal, including keys that were already present. -/
private theorem fill_tables {α : Type} (xs : List α) (init : ValidTables)
    (step : (x : α) → x ∈ xs → ValidTables → Except String (ForInStep ValidTables))
    (valid : ValidTables → Prop) (keys : α → Label → Prop) (base : valid init)
    (advance : ∀ x h s, valid s → ∃ t, step x h s = .ok (.yield t) ∧ valid t ∧
      ∀ l, l ∈ t.val ↔ l ∈ s.val ∨ keys x l) :
    ∃ t, forIn' xs init step = .ok t ∧ valid t ∧
      ∀ l, l ∈ t.val ↔ l ∈ init.val ∨ ∃ x ∈ xs, keys x l := by
  induction xs generalizing init with
  | nil => exact ⟨_, rfl, base, by simp⟩
  | cons x xs ih =>
    obtain ⟨s, run, vs, ks⟩ := advance x List.mem_cons_self init base
    obtain ⟨t, done', vt, kt⟩ := ih s (fun a h => step a (List.mem_cons_of_mem _ h))
      vs (fun a h => advance a (List.mem_cons_of_mem _ h))
    refine ⟨t, ?_, vt, fun l => ?_⟩
    · rw [List.forIn'_cons, run]
      exact done'
    · simp only [kt, ks, List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

private theorem forIn'_array {α β : Type} {m : Type → Type} [Monad m]
    (xs : Array α) (b : β) (f : (a : α) → a ∈ xs → β → m (ForInStep β)) :
    forIn' xs b f = forIn' xs.toList b (fun a h s => f a (by simpa using h) s) := by
  rw [Array.forIn'_toList]

/-- Every stored entry was computed by the corresponding local character evaluator.
This also rules out a read at a different modulus after a key collision. -/
private def Computed (s : ValidTables) : Prop :=
  ∀ l ∈ s.val, ∃ f, characterAt l.1 = .ok f ∧ s.val[l]! = (f l.2).val

theorem allTables_complete (N : ℕ) :
    ∃ s : ValidTables, allTables N = .ok s ∧
      (∀ l ∈ s.val, ∃ f, characterAt l.1 = .ok f ∧ s.val[l]! = (f l.2).val) ∧
      ∀ l : Label, l ∈ s.val ↔ l.1 ∣ N ∧ N ≠ 0 ∧ l.2 ∈ characterLabels l.1 := by
  let keys (d : ℕ) (l : Label) := ∃ a ∈ (characterLabels d).toList, (d,a) = l
  unfold allTables
  simp only [bind_pure]
  suffices h : ∀ (s : ValidTables), Computed s →
      (∀ l : Label, l ∈ s.val ↔ l ∈ ({} : Tables) ∨ ∃ d ∈ divisors N, keys d l) →
      (∀ l : Label, l ∈ s.val ↔ l.1 ∣ N ∧ N ≠ 0 ∧ l.2 ∈ characterLabels l.1) by
    have useLoop {x : Except String ValidTables}
        (good : ∃ t, x = .ok t ∧ Computed t ∧
          ∀ l : Label, l ∈ t.val ↔ l ∈ ({} : Tables) ∨ ∃ d ∈ divisors N, keys d l) :
        ∃ s, x = .ok s ∧ Computed s ∧
          ∀ l : Label, l ∈ s.val ↔ l.1 ∣ N ∧ N ≠ 0 ∧ l.2 ∈ characterLabels l.1 := by
      obtain ⟨t, run, ht, mem⟩ := good
      exact ⟨t, run, ht, h t ht mem⟩
    apply useLoop
    apply fill_tables (divisors N) _ _ Computed keys (by simp [Computed])
    intro d hd s hs
    have dvd := Nat.mem_divisors.mp ((Finset.mem_sort _).mp hd)
    let _ : NeZero d := ⟨(Nat.pos_of_dvd_of_pos dvd.1 (Nat.pos_of_ne_zero dvd.2)).ne'⟩
    obtain ⟨f, hf⟩ := characterAt_exists d
    simp only [hf, bind, Except.bind, forIn'_array]
    have lift {x : Except String ValidTables}
        (good : ∃ t, x = .ok t ∧ Computed t ∧ ∀ l : Label, l ∈ t.val ↔ l ∈ s.val ∨ keys d l) :
        ∃ t, (x >>= fun u => pure (ForInStep.yield u)) = .ok (.yield t) ∧ Computed t ∧
          ∀ l : Label, l ∈ t.val ↔ l ∈ s.val ∨ keys d l := by
      obtain ⟨t, eq, ht⟩ := good
      exact ⟨t, by rw [eq]; rfl, ht⟩
    apply lift
    apply fill_tables _ s _ Computed (fun a l => (d,a) = l) hs
    intro a ha ts hts
    refine ⟨_, rfl, ?_, ?_⟩
    · intro l hl
      by_cases e : (d,a) = l
      · subst l
        exact ⟨f, hf, by simp⟩
      · have mem : l ∈ ts.val := by simpa [Std.HashMap.mem_insert, e] using hl
        simpa only [Std.HashMap.getElem!_insert, beq_eq_false_iff_ne.mpr e, Bool.false_eq_true,
          ↓reduceIte] using hts l mem
    · simp [Std.HashMap.mem_insert, or_comm]
  rintro s _ mem ⟨d,a⟩
  simp [mem, keys, divisors, Nat.mem_divisors, and_assoc]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
