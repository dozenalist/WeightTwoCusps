module

public import Eisenstein.CuspBasis.Search.ExhaustiveComplete
public import Eisenstein.CuspBasis.Search.FieldTiers
public import Eisenstein.CuspBasis.Search.Correctness
import Eisenstein.CuspBasis.Search.LocalLogCoverage
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.ToricSturm
import Dimension.Gamma_0.Index

/-! # Completeness of the field widening loop

The selector can stop at a preferred family of products over any of the smaller fields.
If it reaches the full field, the exhaustive catalogue is available and widening is disabled.
-/

public noncomputable section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search
open Module CongruenceSubgroup

private theorem forIn_isOk_of_mem {α β γ : Type} {x : α} {xs : List α} (hx : x ∈ xs)
    (init : β) (step : α → β → Except String (ForInStep β)) (finish : β → Except String γ)
    (success : ∀ y s, (∃ t, step y s = .ok (.done t) ∧ (finish t).isOk = true) ∨
      (∃ t, step y s = .ok (.yield t) ∧ y ≠ x)) :
    (forIn xs init step >>= finish).isOk = true := by
  induction xs generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.forIn_cons]
    rcases success y init with ⟨t, he, ht⟩ | ⟨t, he, ne⟩
    · rw [he]
      exact ht
    · rw [he]
      exact ih ((List.mem_cons.mp hx).resolve_left ne.symm) t

private theorem widening_catalogue_isOk {m : ℕ} [NeZero m] {k p last dim : ℕ} {ts : Tables}
    {P : ProductColumn → Prop} (inv : InvertsPivots m) (products : Array {c // P c})
    (singles pairs : Unit → Array {c // P c}) (translate : Bool)
    (tr : ∀ c, P c → P { c with prime := p }) :
    let ctx := FourierContext.ofOrder m ts
    ∃ stage cache, searchCatalogueStage ctx (fun c l q => checkedFourierColumn ctx c l q)
      k p last dim products singles true translate tr (some pairs) {} = .ok (stage, cache) := by
  intro ctx
  simp only [searchCatalogueStage, Bool.true_or, ite_true, StateT.run]
  split
  · next pair _ => exact ⟨pair.1, pair.2, rfl⟩
  · next err e =>
      have valid : ∀ c ∈ products.map Subtype.val, P c := by
        intro c hc
        obtain ⟨t, _, rfl⟩ := Array.mem_map.mp hc
        exact t.property
      have ok := widening_searchStage_isOk (ts := ts) (k := k) (d := last) (dim := dim)
        inv _ valid translate tr {}
      dsimp only at ok
      change searchStage _ _ _ _ _ _ _ true _ _ _ _ {} = .error err at e
      rw [e] at ok
      contradiction

private theorem final_catalogue_found {N k m : ℕ} [NeZero N] [NeZero m]
    {p : ℕ} {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (inv : InvertsPivots m) (coverage : CoversPrimitiveLabels N m cat)
    (present : target.Presents χ) (order : target.order ∣ m) (hk : 3 ≤ k)
    (hp : p.Prime) (hs : p ≡ 1 [MOD N]) (translate : Bool)
    (products : Array {c // Admissible N k m p cat.tables target c}) :
    let ctx := FourierContext.ofOrder m cat.tables
    let last := k * (Gamma0 N).index / 12
    let dim := finrank ℂ (cuspFormsWithCharacter k χ)
    ∃ s xs rs cert out, searchCatalogueStage ctx (fun c l q => checkedFourierColumn ctx c l q)
      k p last dim products (fun _ => singleCandidates N k m p cat target)
      false translate (fun _ h => h.translate)
      (some fun _ => exhaustivePairs N k m p cat target) {} =
        .ok (.found s xs rs cert, out) := by
  intro ctx last dim
  have valid : ∀ c ∈ finalOrdinaryColumns N k m p cat target,
      Admissible N k m p cat.tables target c := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Array.mem_map.mp hc
    exact t.property
  have split : (p : ZMod N) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 N).mpr hs
  exact searchCatalogueStage_found_of_exhaustive _ hk _ _ _ _ _ _ _ _ {} valid
    (exhaustive_searchStage_isOk (p := ⟨p, hp.pos⟩) inv coverage present order hk hp split
      valid false translate (fun _ h => h.translate) {})

private theorem findProducts_isOk_of_coverage {N k a : ℕ} [NeZero N]
    {chars : Thunk (Array Character)} {target : Character} {χ : DirichletCharacter ℂ N}
    (hN : N ≠ 1) (hk : 3 ≤ k) (present : target.Presents χ)
    (pos : 0 < target.order) (translate prefer : Bool)
    (inv : ∀ m [NeZero m], InvertsPivots m) (positive : ∀ c ∈ chars.get, 0 < c.order)
    {cat : PrimitiveCatalogue} (prim : primitiveCatalogue N chars.get = .ok cat)
    (coverage : ∀ m [NeZero m], (∀ c ∈ chars.get, c.order ∣ m) → CoversPrimitiveLabels N m cat) :
    (findProducts N k a (k * (Gamma0 N).index / 12) (finrank ℂ (cuspFormsWithCharacter k χ))
      (NeZero.ne N) translate prefer chars target pos).isOk = true := by
  obtain ⟨full, mem, he, dvd⟩ := fieldOrders_contains_exponent chars.get pos positive
  let p := Nat.find (Nat.exists_prime_gt_modEq_one N (NeZero.ne N))
  have hp : p.Prime ∧ N < p ∧ p ≡ 1 [MOD N] :=
    Nat.find_spec (Nat.exists_prime_gt_modEq_one N (NeZero.ne N))
  unfold findProducts
  split
  · rfl
  simp only [hN, false_and, dite_false]
  split
  · next err e => cases e.symm.trans prim
  · next catalogue e =>
    cases e.symm.trans prim
    simp only [pure_bind]
    cases tiers : fieldOrders chars.get target.order pos with
    | mk exponent orders =>
      rw [tiers] at mem he
      change full.val = exponent at he
      apply forIn_isOk_of_mem mem
      intro order state
      dsimp only [StateT.run]
      generalize prodEq : (@ite (Array {c // Admissible N k order.val p cat.tables target c})
        ((prefer && decide (k ≥ 4)) = true) _ _ _) = products
      let _ : NeZero order.val := ⟨order.property.1.ne'⟩
      by_cases hm : order.val = exponent
      · have eq : order = full := Subtype.ext (hm.trans he.symm)
        subst order
        obtain ⟨s, xs, rs, cert, cache, run⟩ := final_catalogue_found (inv _)
          (coverage _ dvd) present full.property.2 hk hp.1 hp.2.2 translate products
        rw [show (full.val != exponent) = false by simp [he], run]
        exact Or.inl ⟨_, rfl, rfl⟩
      · obtain ⟨stage, cache, run⟩ := widening_catalogue_isOk
          (ts := cat.tables) (k := k) (p := p) (last := k * (Gamma0 N).index / 12)
          (dim := finrank ℂ (cuspFormsWithCharacter k χ)) (inv order.val) products
          (fun _ => singleCandidates N k order.val p cat target)
          (fun _ => exhaustivePairs N k order.val p cat target) translate (fun _ h => h.translate)
        rw [show (order.val != exponent) = true by simp [hm], run]
        cases stage with
        | found => exact Or.inl ⟨_, rfl, rfl⟩
        | widen => exact Or.inr ⟨_, rfl, fun eq => hm (eq ▸ he)⟩

/-- Every valid query succeeds as soon as the full-level specialization, inversion, and
primitive catalogue coverage have been established. The statement covers both search flags. -/
theorem basis_isOk_of_coverage {N k a : ℕ} [NeZero N] (hk : 3 ≤ k) (ha : 0 < a)
    (bound : a ≤ N) (cop : a.Coprime N) (translate prefer : Bool)
    (inv : ∀ m [NeZero m], InvertsPivots m)
    (full : (basis 1 k 1 translate prefer).isOk = true)
    (prim : ∀ cs target, lookupTarget N a = .ok (cs, target) → N ≠ 1 →
      ∃ cat, primitiveCatalogue N cs.get = .ok cat ∧
        ∀ m [NeZero m], (∀ c ∈ cs.get, c.order ∣ m) → CoversPrimitiveLabels N m cat) :
    (basis N k a translate prefer).isOk = true := by
  by_cases hN : N = 1
  · subst N
    rw [show a = 1 by omega]
    exact full
  obtain ⟨cs, target, tab⟩ : ∃ cs target, lookupTarget N a = .ok (cs, target) :=
    characterCatalogue_exists ha bound cop
  obtain ⟨cat, table, coverage⟩ := prim cs target tab hN
  obtain ⟨χ, present⟩ := TargetLaws.exists_character (l := (N, a)) (lookupTarget_laws tab)
  let dim := finrank ℂ (cuspFormsWithCharacter k χ)
  let last := k * ⌊CharacterDimension.indexTerm N⌋₊ / 12
  have dimEq : dimension k target = .ok dim := dimension_eq_finrank present (by omega)
  have index : ⌊CharacterDimension.indexTerm N⌋₊ = (Gamma0 N).index := by
    change ⌊CongruenceIndex.psi N⌋₊ = _
    rw [← CongruenceIndex.Gamma0_index', Nat.floor_natCast]
  have valid : (a == 0 || a > N || a.gcd N != 1) = false := by
    simp [ha.ne', Nat.not_lt.mpr bound, cop.gcd_eq_one]
  have good := findProducts_isOk_of_coverage (a := a) hN hk present (lookupTarget_laws tab).2.1
    translate prefer inv (lookupTarget_orders_pos tab) table coverage
  rw [← index] at good
  unfold basis searchBasis
  simp only [NeZero.ne N, dite_false, Nat.not_lt.mpr (show 2 ≤ k by omega), valid,
    Bool.false_eq_true, ite_false]
  split
  · next err e => cases e.symm.trans tab
  · next pair e =>
    cases e.symm.trans tab
    cases run : findProducts N k a last dim (NeZero.ne N) translate prefer cs target
        (lookupTarget_laws tab).2.1 with
    | error =>
      dsimp only [last, dim] at run
      simp [run, Except.isOk, Except.toBool] at good
    | ok out =>
      dsimp only [last] at run
      simp only [bind, Except.bind, dimEq, run, pure, Except.pure, Functor.map,
        Except.map, Except.isOk, Except.toBool]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
