module

public import Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.CharacterIndex
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.Candidates
import Std.Data.HashMap.Lemmas

/-! # Coverage of the executable primitive-character index

An insertion may replace a previous entry with the same signature. In either case, the
returned label belongs to the table, passes the primitive test, and has the requested signature.
-/

open Std
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private theorem inducedIndex_exists (cs : Array Character) (ts : GoodTables) (c : Character)
    (present : ∃ l ∈ ts.val, PrimitiveKernel l ts.val[l]! ∧ sig cs ts.val[l]! = sig cs c) :
    ∃ v : Primitive ts, (inducedIndex cs ts)[sig cs c]? = some v ∧
      v.val ∈ ts.val ∧ sig cs ts.val[v.val]! = sig cs c := by
  let contains (m : HashMap (ℕ × Array ℕ) (Primitive ts)) :=
    ∃ v, m[sig cs c]? = some v ∧ v.val ∈ ts.val ∧ sig cs ts.val[v.val]! = sig cs c
  suffices ∀ (xs : List {l // l ∈ ts.val.keys}) m, contains m ∨
      (∃ x ∈ xs, PrimitiveKernel x.val ts.val[x.val]! ∧ sig cs ts.val[x.val]! = sig cs c) →
      contains (xs.foldl (insertCandidate ts cs) m) by
    obtain ⟨l, hl, hk, hs⟩ := present
    exact this ts.val.keys.attach {} (Or.inr
      ⟨⟨l, HashMap.mem_keys.mpr hl⟩, List.mem_attach .., hk, hs⟩)
  intro xs m h
  induction xs generalizing m with
  | nil => simpa using h
  | cons x xs ih =>
    apply ih
    by_cases hit : PrimitiveKernel x.val ts.val[x.val]! ∧ sig cs ts.val[x.val]! = sig cs c
    · have hx := HashMap.mem_keys.mp x.property
      left
      exact ⟨⟨x.val, ts.property _ hx, hit.1⟩, by simp [insertCandidate, hit.1, hit.2], hx, hit.2⟩
    rcases h with ⟨v, hv, mem, same⟩ | ⟨y, hy, good⟩
    · left
      refine ⟨v, ?_, mem, same⟩
      by_cases hp : PrimitiveKernel x.val ts.val[x.val]!
      · have ne : sig cs ts.val[x.val]! ≠ sig cs c := fun eq => hit ⟨hp, eq⟩
        simp [insertCandidate, hp, HashMap.getElem?_insert, ne, hv]
      · simpa [insertCandidate, hp] using hv
    · right
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (hit good).elim
      · exact ⟨y, hy, good⟩

/-- A primitive representative of every ambient signature suffices for successful lookup,
and the actual labels returned by the selector still realize all those signatures. -/
private theorem primitiveCatalogue_of_signatures {N : ℕ} {cs : Array Character} {ts : GoodTables}
    (hne : N ≠ 1) (ht : allTables N = .ok ts)
    (hs : ∀ c ∈ cs, ∃ l ∈ ts.val, PrimitiveKernel l ts.val[l]! ∧ sig cs ts.val[l]! = sig cs c) :
    ∃ cat, primitiveCatalogue N cs = .ok cat ∧ cat.tables = ts.val ∧
      ∀ c ∈ cs, ∃ l ∈ cat.labels, l ∈ ts.val ∧ PrimitiveKernel l ts.val[l]! ∧
        sig cs ts.val[l]! = sig cs c := by
  have lookup (x : {c // c ∈ cs}) : ∃ v, lookupInduced cs ts x.val = .ok v ∧
      v.val.primitive ∈ ts.val ∧ sig cs ts.val[v.val.primitive]! = sig cs x.val := by
    obtain ⟨v, eq, mem, same⟩ := inducedIndex_exists cs ts x.val (hs _ x.property)
    refine ⟨⟨⟨x.val, v.val⟩, v.property⟩, ?_, mem, same⟩
    rw [lookupInduced, eq]
    rfl
  choose f hf using lookup
  have run : cs.mapM (lookupInduced cs ts) = .ok (cs.attach.map f) := by
    calc
      _ = (cs.attach.map Subtype.val).mapM (lookupInduced cs ts) := by
        rw [Array.attach_map_subtype_val]
      _ = cs.attach.mapM (lookupInduced cs ts ∘ Subtype.val) := Array.mapM_map
      _ = cs.attach.mapM (pure ∘ f) := by
        rw [show lookupInduced cs ts ∘ Subtype.val = (pure ∘ f : _ → Except String _) from
          funext fun x => (hf x).1]
      _ = _ := Array.mapM_pure
  refine ⟨⟨ts.val, cs.attach.map f⟩, ?_, rfl, ?_⟩
  · rw [primitiveCatalogue_eq (by simp [hne]) ht, run]
    rfl
  · intro c hc
    let x : {c // c ∈ cs} := ⟨c, hc⟩
    refine ⟨(f x).val.primitive, ?_, (hf x).2.1, (f x).property.2, (hf x).2.2⟩
    exact List.mem_map.mpr ⟨f x, Array.mem_toList_iff.mpr
      (Array.mem_map.mpr ⟨x, Array.mem_attach .., rfl⟩), rfl⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
