module

public import Eisenstein.CuspBasis.Search.PrimitiveTest
public import Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.TableCoverage
import all Eisenstein.CuspBasis.Search.LocalLogCoverage
import all Eisenstein.CuspBasis.Search.PrimitiveIndex
import all Eisenstein.CuspBasis.Search.CharacterCoverage
import all Eisenstein.CuspBasis.Search.CharacterIndex
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.LabelSemantics
import all Eisenstein.CuspBasis.Search.CharacterSemantics
import all Eisenstein.CuspBasis.Search

/-! Coverage of the primitive catalogue obtained by matching characters on ambient units. -/

noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N a : ℕ} [NeZero N] {cs : Array Character}

/-- A character's exponent at a natural unit representative is reduced and determines its value. -/
private theorem read_unit {c : Character} {χ : DirichletCharacter ℂ N}
    (h : c.Presents χ) {x : ℕ} (hx : x.Coprime N) :
    let _ : NeZero c.order := ⟨h.order_ne_zero⟩
    c.exponent x < c.order ∧
      χ (x : ZMod N) = ZMod.stdAddChar (1 : ZMod c.order) ^ c.exponent x := by
  let _ : NeZero c.order := ⟨h.order_ne_zero⟩
  have lt := h.reduced (ZMod.unitOfCoprime x hx)
  have val := h.onUnits (ZMod.unitOfCoprime x hx)
  simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast, exponent_mod h.level, stdAddChar_natCast]
    at lt val
  exact ⟨lt, val⟩

private theorem ambient_tables {t : Character} {tables : Thunk (Array Character)}
    (lookup : lookupTarget N a = .ok (tables, t)) (hne : N ≠ 1) :
    ∃ f, characterAt N = .ok f ∧ tables.get = (characterLabels N).map fun i => (f i).val := by
  obtain ⟨f, hf⟩ := characterAt_exists N
  simp only [lookupTarget, characterCatalogue, hne, false_and, ↓reduceIte,
    generalCharacterCatalogue, hf, bind, Except.bind, pure, Except.pure] at lookup
  split at lookup
  · contradiction
  cases lookup
  refine ⟨f, hf, ?_⟩
  change (characterLabels N).map _ = _
  congr 1
  funext i
  split
  · next eq => rw [beq_iff_eq.mp eq]
  · rfl

omit [NeZero N] in
private theorem ambient_units {f : (a : ℕ) → {c // TargetLaws N a c}}
    (eq : cs = (characterLabels N).map fun i => (f i).val) :
    cs.map (·.label.2) = characterLabels N := by
  rw [eq, Array.map_map]
  simp [Function.comp_def, (f _).property.1]

private theorem root_congr {n m : ℕ} [NeZero n] [NeZero m] (eq : n = m) :
    ZMod.stdAddChar (1 : ZMod n) = ZMod.stdAddChar (1 : ZMod m) := by
  subst m
  rfl

private theorem same_signature {n : ℕ} [NeZero n] {d c : Character}
    {ψ : DirichletCharacter ℂ n} {χ : DirichletCharacter ℂ N} (hd : d.Presents ψ)
    (hc : c.Presents χ) (dvd : n ∣ N) (units : cs.map (·.label.2) = characterLabels N)
    (order : d.order = c.order) (lift : ψ.changeLevel dvd = χ) : sig cs d = sig cs c := by
  simp only [sig, units, order, Prod.mk.injEq, true_and]
  apply Array.map_congr_left
  intro x hx
  have cop : x.Coprime N :=
    (show (1 ≤ x ∧ x < 1 + N) ∧ x.gcd N = 1 by simpa [characterLabels] using hx).2
  let _ : NeZero c.order := ⟨hc.order_ne_zero⟩
  obtain ⟨lt, val⟩ := read_unit hd (cop.coprime_dvd_right dvd)
  obtain ⟨lt', val'⟩ := read_unit hc cop
  have e := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ dvd (ZMod.unitOfCoprime x cop)
  simp only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast dvd, lift, val', val] at e
  have eq : ZMod.stdAddChar (1 : ZMod c.order) ^ d.exponent x =
      ZMod.stdAddChar (1 : ZMod c.order) ^ c.exponent x := by
    let _ : NeZero d.order := ⟨hd.order_ne_zero⟩
    exact (congrArg (· ^ d.exponent x) (root_congr order).symm).trans e.symm
  exact (stdAddChar_primitive c.order).pow_inj (order ▸ lt) lt' eq

private theorem lift_of_signature {n : ℕ} [NeZero n] {d c : Character}
    {ψ : DirichletCharacter ℂ n} {χ : DirichletCharacter ℂ N} (hd : d.Presents ψ)
    (hc : c.Presents χ) (dvd : n ∣ N) (units : cs.map (·.label.2) = characterLabels N)
    (hne : N ≠ 1) (sigEq : sig cs d = sig cs c) : ψ.changeLevel dvd = χ := by
  obtain ⟨order, values⟩ := Prod.mk.inj sigEq
  rw [units] at values
  apply MulChar.ext
  intro u
  let x := (u : ZMod N).val
  have cop : x.Coprime N := ZMod.val_coe_unit_coprime u
  have pos : 0 < x := Nat.pos_of_ne_zero (by
    intro e
    exact hne (by simpa [e] using cop.gcd_eq_one))
  have mem : x ∈ characterLabels N := by
    have : x < N := ZMod.val_lt _
    simp [characterLabels, cop.gcd_eq_one]
    omega
  have eq : d.exponent x = c.exponent x := Array.map_eq_map_iff.mp values x mem
  rw [← ZMod.natCast_zmod_val (u : ZMod N)]
  have e := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ dvd (ZMod.unitOfCoprime x cop)
  simp only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast dvd] at e
  refine e.trans ?_
  let _ : NeZero c.order := ⟨hc.order_ne_zero⟩
  rw [(read_unit hd (cop.coprime_dvd_right dvd)).2, (read_unit hc cop).2, eq]
  let _ : NeZero d.order := ⟨hd.order_ne_zero⟩
  exact congrArg (· ^ c.exponent x) (root_congr order)

private theorem primitive_signature {n : ℕ} [NeZero n] {ts : GoodTables}
    (tables : ∀ l ∈ ts.val, ∃ f, characterAt l.1 = .ok f ∧ ts.val[l]! = (f l.2).val)
    (mem : ∀ l : Label, l ∈ ts.val ↔ l.1 ∣ N ∧ N ≠ 0 ∧ l.2 ∈ characterLabels l.1)
    (units : cs.map (·.label.2) = characterLabels N)
    {c : Character} {χ : DirichletCharacter ℂ N} (hc : c.Presents χ)
    (order : c.order = orderOf χ) {ψ : DirichletCharacter ℂ n} (dvd : n ∣ N)
    (prim : ψ.IsPrimitive) (lift : ψ.changeLevel dvd = χ) :
    ∃ l ∈ ts.val, PrimitiveKernel l ts.val[l]! ∧ sig cs ts.val[l]! = sig cs c := by
  obtain ⟨f, hf⟩ := characterAt_exists n
  obtain ⟨a, ha, hψ⟩ := characterAt_surjective hf ψ
  have key := (mem (n, a)).mpr ⟨dvd, NeZero.ne N, ha⟩
  obtain ⟨g, hg, read⟩ := tables (n, a) key
  cases hg.symm.trans hf
  refine ⟨(n, a), key, ?_⟩
  rw [read]
  refine ⟨hψ.primitiveKernel_iff.mpr prim, same_signature hψ hc dvd units ?_ lift⟩
  rw [characterAt_orderOf hf ha hψ, order, ← lift,
    orderOf_injective _ (DirichletCharacter.changeLevel_injective dvd)]

/-- The exact primitive tables used by the search at a nontrivial level contain a
representative of every primitive character at every divisor, in the final field. -/
public theorem primitiveCatalogue_complete {t : Character} {chars : Thunk (Array Character)}
    (lookup : lookupTarget N a = .ok (chars, t)) (hne : N ≠ 1) :
    ∃ cat, primitiveCatalogue N chars.get = .ok cat ∧
      ∀ m [NeZero m], (∀ c ∈ chars.get, c.order ∣ m) → CoversPrimitiveLabels N m cat := by
  obtain ⟨f, hf, ambient⟩ := ambient_tables lookup hne
  have units := ambient_units ambient
  obtain ⟨ts, ht, tables, keys⟩ := allTables_complete N
  have found (c) (hc : c ∈ chars.get) : ∃ l ∈ ts.val, PrimitiveKernel l ts.val[l]! ∧
      sig chars.get ts.val[l]! = sig chars.get c := by
    rw [ambient] at hc
    obtain ⟨i, hi, rfl⟩ := Array.mem_map.mp hc
    obtain ⟨χ, hχ⟩ := TargetLaws.exists_character (l := (N, i)) (f i).property
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact primitive_signature (ts := ts) tables keys units hχ (characterAt_orderOf hf hi hχ)
      χ.conductor_dvd_level χ.primitiveCharacter_isPrimitive χ.changeLevel_primitiveCharacter
  obtain ⟨cat, run, eq, matches'⟩ := primitiveCatalogue_of_signatures hne ht found
  refine ⟨cat, run, fun m _ orders => coversPrimitiveLabels_of_presentations ?_⟩
  intro n ψ dvd prim
  obtain ⟨i, hi, present⟩ := characterAt_surjective hf (ψ.changeLevel dvd)
  have hc : (f i).val ∈ chars.get := by
    rw [ambient]
    exact Array.mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨⟨d, b⟩, inCat, key, primitive, hs⟩ := matches' _ hc
  have dd : d ∣ N := ((keys _).mp key).1
  let _ : NeZero d := ⟨(Nat.pos_of_dvd_of_pos dd (NeZero.pos N)).ne'⟩
  have entry := ts.property _ key
  obtain ⟨φ, hφ⟩ := TargetLaws.exists_character (l := (d, b)) entry.laws
  have lift := lift_of_signature hφ present dd units hne hs
  have cond := congrArg DirichletCharacter.conductor lift
  have primitive' : φ.IsPrimitive := hφ.primitiveKernel_iff.mp primitive
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel,
    (DirichletCharacter.isPrimitive_def _).mp prim,
    (DirichletCharacter.isPrimitive_def _).mp primitive'] at cond
  change d = n.val at cond
  subst d
  refine ⟨b, inCat, ?_⟩
  rw [eq]
  exact ⟨entry, (Prod.mk.inj hs).1.symm ▸ orders _ hc,
    (DirichletCharacter.changeLevel_injective dvd lift) ▸ hφ⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
