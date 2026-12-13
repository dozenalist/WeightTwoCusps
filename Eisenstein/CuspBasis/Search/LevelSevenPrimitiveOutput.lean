module

public import Eisenstein.CuspBasis.Search.LevelSevenPrimitive
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.CharacterIndex
import all Eisenstein.CuspBasis.Search.CheckedReduction
import all Mathlib.Data.List.Sort
import Std.Data.HashMap.Lemmas

/-! Checking the primitive catalogue without reducing the internal hash buckets. -/

open Std
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search
variable {α K V : Type} [BEq K] [LawfulBEq K] [Hashable K]

private def insertSome (f : α → Option (K × V)) (m : HashMap K V) (x : α) : HashMap K V :=
  match f x with
  | none => m
  | some (k, v) => m.insert k v

/-- A unique prescribed value can be read after traversing the hash keys in
their implementation order. No bucket index has to be reduced to a numeral. -/
private theorem lookup_unique_fold (f : α → Option (K × V)) (xs : List α)
    (m : HashMap K V) (k : K) (v : V)
    (unique : ∀ x ∈ xs, ∀ w, f x = some (k, w) → w = v)
    (present : m[k]? = some v ∨ ∃ x ∈ xs, f x = some (k, v)) :
    (xs.foldl (insertSome f) m)[k]? = some v := by
  induction xs generalizing m with
  | nil => simpa using present
  | cons x xs ih =>
    apply ih _ (fun y hy => unique y (List.mem_cons_of_mem x hy))
    cases eq : f x with
    | none =>
      simpa [insertSome, eq] using present
    | some pair =>
      obtain ⟨key, w⟩ := pair
      by_cases hit : key = k
      · subst key
        have val := unique x List.mem_cons_self w eq
        exact Or.inl (by simp [insertSome, eq, val])
      · rcases present with hm | ⟨y, hy, found⟩
        · exact Or.inl (by simp [insertSome, eq, HashMap.getElem?_insert, hit, hm])
        · rcases List.mem_cons.mp hy with rfl | hy
          · simp_all
          · exact Or.inr ⟨y, hy, found⟩

private def candidate (ts : GoodTables) (cs : Array Character)
    (x : {l // l ∈ ts.val.keys}) : Option ((Nat × Array Nat) × Primitive ts) :=
  if h : PrimitiveKernel x.val ts.val[x.val]! then
    some (sig cs ts.val[x.val]!, ⟨x.val, ts.property x.val (HashMap.mem_keys.mp x.property), h⟩)
  else none

private theorem inducedIndex_read (cs : Array Character) (ts : GoodTables) (c : Character)
    (l : Primitive ts) (mem : l.val ∈ ts.val)
    (same : sig cs ts.val[l.val]! = sig cs c)
    (uniq : ∀ k ∈ ts.val, PrimitiveKernel k ts.val[k]! → sig cs ts.val[k]! = sig cs c → k = l.val) :
    (inducedIndex cs ts)[sig cs c]? = some l := by
  have sameStep : insertCandidate ts cs = insertSome (candidate ts cs) := by
    funext m x
    by_cases h : PrimitiveKernel x.val ts.val[x.val]! <;>
      simp [insertCandidate, candidate, insertSome, h]
  rw [inducedIndex, sameStep]
  apply lookup_unique_fold
  · rintro ⟨key,hkey⟩ _ other h
    unfold candidate at h
    split at h
    · obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact Subtype.ext (uniq key (HashMap.mem_keys.mp hkey) ‹_› eq)
    · contradiction
  · right
    refine ⟨⟨l, HashMap.mem_keys.mpr mem⟩, List.mem_attach .., ?_⟩
    simp [candidate, l.property.2, same]

private theorem divisors_seven : divisors 7 = [1, 7] := by
  rw [divisors, (by decide : Nat.Prime 7).divisors,
      Finset.sort_insert _ (by simp) (by decide)]
  simp

private theorem labels_one : characterLabels 1 = #[1] := by decide +kernel
private theorem labels_seven : characterLabels 7 = #[1, 2, 3, 4, 5, 6] := by decide +kernel

private theorem forArray {α β : Type} {m : Type → Type} [Monad m]
    (xs : Array α) (b : β) (f : (a : α) → a ∈ xs → β → m (ForInStep β)) :
    forIn' xs b f = forIn' xs.toList b (fun a h s => f a (by simpa using h) s) := by
  rw [Array.forIn'_toList]

private theorem allTables_seven_of_tables (f1 f7)
    (h1 : characterAt 1 = .ok f1) (h7 : characterAt 7 = .ok f7) :
    ∃ ts : GoodTables, allTables 7 = .ok ts ∧
      ts.val = insertSevenTables (f1 1).val (fun a => (f7 a).val) := by
  unfold allTables
  simp only [divisors_seven, List.forIn'_cons, List.forIn'_nil, h1, h7,
    labels_one, labels_seven, forArray, bind, Except.bind,
    pure, Except.pure]
  exact ⟨_, rfl, rfl⟩

private theorem atSeven (j : Fin 6) :
    (characterAt 7).toOption.map (fun f => (f (j.val + 1)).val) =
      some levelSevenTables[j.val]! := by
  have h := congrArg (fun r : Except String (Thunk (Array Character) × Character) =>
    r.toOption.map Prod.snd) (lookupTarget_seven j)
  have coprime : (j.val + 1).gcd 7 = 1 := by
    fin_cases j <;> decide
  have small : ¬7 ≤ j.val := by omega
  cases eq : characterAt 7 with
  | error =>
    simp [lookupTarget, characterCatalogue, generalCharacterCatalogue, coprime, small,
      eq, Except.toOption, bind, Except.bind, pure, Except.pure] at h
  | ok =>
    simpa [lookupTarget, characterCatalogue, generalCharacterCatalogue, coprime, small,
      eq, Except.toOption, bind, Except.bind, pure, Except.pure] using h

attribute [local cbv_eval] reflectiveMap reflectiveRange forInRange_eq_list

private theorem someTablesSeven : ∃ ts : GoodTables, allTables 7 = .ok ts ∧
    ts.val = insertSevenTables levelOneCharacter (fun a => levelSevenTables[a - 1]!) := by
  have one : (characterAt 1).toOption.map (fun f => (f 1).val) = some levelOneCharacter := by
    cbv
  cases h₁ : characterAt 1 with
  | error => simp [h₁, Except.toOption] at one
  | ok f₁ =>
    simp only [h₁, Except.toOption, Option.map_some, Option.some.injEq] at one
    cases h₇ : characterAt 7 with
    | error =>
      have h := atSeven 0
      simp [h₇, Except.toOption] at h
    | ok f₇ =>
      have read (j : Fin 6) : (f₇ (j.val + 1)).val = levelSevenTables[j.val]! := by
        simpa [h₇, Except.toOption] using atSeven j
      obtain ⟨ts, run, e⟩ := allTables_seven_of_tables f₁ f₇ h₁ h₇
      refine ⟨ts, run, e.trans ?_⟩
      simp only [insertSevenTables, one, Nat.reduceSub]
      rw [show (f₇ 1).val = _ from read 0, show (f₇ 2).val = _ from read 1,
        show (f₇ 3).val = _ from read 2, show (f₇ 4).val = _ from read 3,
        show (f₇ 5).val = _ from read 4, show (f₇ 6).val = _ from read 5]
      rfl

private theorem seven_label_mem (j : Fin 6) : sevenPrimitiveLabel j ∈ sevenPrimitiveTables := by
  fin_cases j <;>
    simp [sevenPrimitiveLabel, sevenPrimitiveTables, insertSevenTables, HashMap.mem_insert]

private theorem seven_keys {l : Label} (hl : l ∈ sevenPrimitiveTables) :
    l = (1,1) ∨ ∃ j : Fin 6, l = (7,j.val+1) := by
  simp only [sevenPrimitiveTables, insertSevenTables, HashMap.mem_insert, beq_iff_eq,
    HashMap.not_mem_empty, or_false] at hl
  rcases hl with h | h | h | h | h | h | h <;> subst l <;> first
  | exact Or.inl rfl
  | exact Or.inr ⟨0,rfl⟩
  | exact Or.inr ⟨1,rfl⟩
  | exact Or.inr ⟨2,rfl⟩
  | exact Or.inr ⟨3,rfl⟩
  | exact Or.inr ⟨4,rfl⟩
  | exact Or.inr ⟨5,rfl⟩

private abbrev χ7 (j : Fin 6) := levelSevenTables[j.val]!

private theorem seven_same (j : Fin 6) :
    sig levelSevenTables sevenPrimitiveTables[sevenPrimitiveLabel j]! =
      sig levelSevenTables (χ7 j) := by
  unfold sevenPrimitiveLabel
  split
  · have hj : j = 0 := Fin.ext ‹_›
    subst j
    rw [sevenTables_one]
    decide +kernel
  · rw [sevenTables_at]

private theorem seven_unique (j : Fin 6) (l : Label) (hl : l ∈ sevenPrimitiveTables)
    (hp : PrimitiveKernel l sevenPrimitiveTables[l]!)
    (hs : sig levelSevenTables sevenPrimitiveTables[l]! =
      sig levelSevenTables (χ7 j)) : l = sevenPrimitiveLabel j := by
  rcases seven_keys hl with rfl | ⟨i,rfl⟩
  · rw [sevenTables_one] at hs
    exact (by decide +kernel : ∀ t : Fin 6,
      sig levelSevenTables levelOneCharacter = sig levelSevenTables (χ7 t) →
        (1, 1) = sevenPrimitiveLabel t) j hs
  · rw [sevenTables_at] at hp hs
    have ij := (by decide +kernel : ∀ x y : Fin 6,
      sig levelSevenTables (χ7 x) = sig levelSevenTables (χ7 y) → x = y) i j hs
    subst i
    by_cases hz : j.val = 0
    · have hj : j = 0 := Fin.ext hz
      subst j
      exact False.elim ((by decide +kernel : ¬ PrimitiveKernel (7,1) (χ7 0)) hp)
    · simp [sevenPrimitiveLabel, hz]

/-- The native hash-based catalogue in ambient Conrey order, including the
conductor-one character inducing the principal character modulo seven. -/
public theorem primitiveCatalogue_seven :
    primitiveCatalogue 7 levelSevenTables = .ok sevenPrimitiveCatalogue := by
  obtain ⟨⟨t, prop⟩,run,eq⟩ := someTablesSeven
  change t = sevenPrimitiveTables at eq
  subst t
  let ts : GoodTables := ⟨sevenPrimitiveTables,prop⟩
  rw [primitiveCatalogue_eq (ts := ts) (by simp) run]
  let v (i : Fin 6) : Primitive ts := ⟨sevenPrimitiveLabel i, sevenPrimitiveEntry i⟩
  let result (i : Fin 6) := (⟨⟨χ7 i, sevenPrimitiveLabel i⟩, sevenPrimitiveEntry i⟩ :
    {c : InducedCharacter // TableEntry c.primitive ts.val[c.primitive]! ∧
      PrimitiveKernel c.primitive ts.val[c.primitive]!})
  have good (i : Fin 6) : lookupInduced levelSevenTables ts (χ7 i) = .ok (result i) := by
    unfold lookupInduced
    rw [inducedIndex_read levelSevenTables ts (χ7 i) (v i) (seven_label_mem i)
      (seven_same i) (seven_unique i)]
    rfl
  have inputs : sevenIndices.map χ7 = levelSevenTables := by rw [reflectiveMap]; rfl
  have read : levelSevenTables.mapM (lookupInduced levelSevenTables ts) =
      .ok (sevenIndices.map result) := by
    calc
      _ = (sevenIndices.map χ7).mapM (lookupInduced levelSevenTables ts) :=
        congrArg (fun cs => cs.mapM (lookupInduced levelSevenTables ts)) inputs.symm
      _ = sevenIndices.mapM ((lookupInduced levelSevenTables ts) ∘ χ7) := Array.mapM_map
      _ = sevenIndices.mapM (pure ∘ result) := by
        rw [show lookupInduced levelSevenTables ts ∘ χ7 =
          (pure ∘ result : Fin 6 → Except String _) from funext good]
      _ = _ := Array.mapM_pure
  rw [read]
  rfl

public theorem primitiveCharacters_seven :
    primitiveCharacters 7 levelSevenTables = .ok (sevenPrimitiveTables, sevenInduced) := by
  rw [primitiveCharacters, primitiveCatalogue_seven]
  change Except.ok
    (sevenPrimitiveCatalogue.tables, sevenPrimitiveCatalogue.induced.map Subtype.val) = _
  rw [sevenPrimitiveCatalogue_induced]
  rfl

end WeightTwoCusps.Eisenstein.CuspBasis.Search
