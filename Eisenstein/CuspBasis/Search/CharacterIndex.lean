module

import all Eisenstein.CuspBasis.Search.Characters
import Std.Data.HashMap.Lemmas

/-! # The primitive-character signature index

Factor the native catalogue traversal into construction of its signature index and
an ordered lookup for each ambient character. This keeps the internal order of hash
buckets out of both the general coverage proof and proofs of concrete catalogues.
-/

open Std
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private abbrev GoodTables := {ts : Tables // ∀ l ∈ ts, TableEntry l ts[l]!}
private abbrev Primitive (ts : GoodTables) :=
  {l : WeightTwoCusps.Eisenstein.CuspBasis.Label //
    TableEntry l ts.val[l]! ∧ PrimitiveKernel l ts.val[l]!}
private def sig (cs : Array Character) (c : Character) :=
  (c.order, (cs.map (·.label.2)).map c.exponent)

private def insertCandidate (ts : GoodTables) (cs : Array Character)
    (m : HashMap (Nat × Array Nat) (Primitive ts)) (x : {l // l ∈ ts.val.keys}) :=
  if h : PrimitiveKernel x.val ts.val[x.val]! then
    m.insert (sig cs ts.val[x.val]!) ⟨x.val, ts.property x.val (HashMap.mem_keys.mp x.property), h⟩
  else m

private def inducedIndex (cs : Array Character) (ts : GoodTables) :=
  ts.val.keys.attach.foldl (insertCandidate ts cs) {}

private def lookupInduced (cs : Array Character) (ts : GoodTables) (c : Character) : Except String
    {v : InducedCharacter // TableEntry v.primitive ts.val[v.primitive]! ∧
      PrimitiveKernel v.primitive ts.val[v.primitive]!} := do
  let some found := (inducedIndex cs ts)[sig cs c]?
    | throw s!"missing primitive character for {c.label}"
  return ⟨⟨c, found.val⟩, found.property⟩

private theorem pullYield {m : Type → Type} [Pure m] {β : Type} {P : Prop} [Decidable P]
    (yes : P → β) (no : β) :
    (if h : P then pure (.yield (yes h)) else pure (.yield no) : m (ForInStep β)) =
      pure (.yield (if h : P then yes h else no)) := by split <;> rfl

private theorem primitiveCatalogue_eq {n : Nat} {cs : Array Character} {ts : GoodTables}
    (hn : ¬ (n = 1 ∧ cs = #[levelOneCharacter])) (h : allTables n = .ok ts) :
    primitiveCatalogue n cs = (do
      let inds ← cs.mapM (lookupInduced cs ts)
      return ⟨ts.val, inds⟩) := by
  simp only [primitiveCatalogue, hn, ↓reduceIte, h, bind, Except.bind]
  simp only [pullYield, List.forIn'_pure_yield_eq_foldl]
  rfl

end WeightTwoCusps.Eisenstein.CuspBasis.Search
