module

public import Eisenstein.CuspBasis.Search.ExhaustiveComplete
public import Eisenstein.CuspBasis.Search.LevelOneOutput
public import Eisenstein.CuspBasis.Search.Selected
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Soundness
import all Eisenstein.CuspBasis.Search.SturmSpan
import all Eisenstein.CuspBasis.Search.LevelOneSpan
import all Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.TargetLoop
import all Eisenstein.CuspBasis.Search.RetainedSpanning

/-! Completeness of the specialized full-level selector, at arbitrary weight. -/

public noncomputable section
open Module CongruenceSubgroup UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private abbrev principal := (1 : DirichletCharacter ℂ 1)

private theorem full_level_span {k : ℕ} (hk : 3 ≤ k)
    (h : Metadata 1 k 1 2 levelOneTables levelOneCharacter
      ((levelOneCandidates k ++ levelOneSingles k).map Subtype.val)) :
    (LinearMap.range (cuspToModFormCharSpace (k : ℤ) principal.toUnitHom)).map
      (sturmPrefixMap k principal) ≤ ordinaryColumnSpan 1 levelOneTables
        (k * (Gamma0 1).index / 12)
        ((levelOneCandidates k ++ levelOneSingles k).map Subtype.val) := by
  let cols := (levelOneCandidates k ++ levelOneSingles k).map Subtype.val
  let b : BasisData := ⟨1, k, 1, k * (Gamma0 1).index / 12, 1, cols, #[], #[]⟩
  let _ : NeZero b.fieldOrder := (inferInstance : NeZero 1)
  let model := modelsOfMetadata (b := b) (k := k) (p := 2) (presents_levelOne principal)
    (by omega) rfl Nat.prime_two (Subsingleton.elim _ _) h
  apply model.ordinary_span_sturm_iff.mpr
  let eval : modFormCharSpace (k : ℤ) principal.toUnitHom →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun f => f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective eval := fun _ _ e => Subtype.ext (DFunLike.ext' e)
  rw [← Submodule.map_le_map_iff_of_injective inj (LinearMap.range _) (Submodule.span ℂ _),
    Submodule.map_span, ← Set.range_comp]
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  refine Submodule.span_mono ?_ (cusp_mem_levelOneOrdinarySpan hk f (tableCharacter levelOneTables))
  rintro _ ⟨c, hc, rfl⟩
  have hmem : c ∈ cols := by simpa only [cols, Array.map_append, Set.mem_ofPred_eq] using hc
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
  exact ⟨⟨i, hi⟩, model.form _ (Array.getElem_mem hi)⟩

private theorem ordinary_levelOne_found {k : ℕ} (hk : 3 ≤ k) (inv : InvertsPivots 1)
    (read : LevelOneReader) :
    ∃ b, selectLevelOne k (finrank ℂ (cuspFormsWithCharacter k principal)) read = .ok b := by
  let P := Admissible 1 k 1 2 levelOneTables levelOneCharacter
  let ctx := FourierContext.ofOrder 1 levelOneTables
  let reader : ColumnReader ctx := fun c l q => pure (read c l q)
  have total : reader.Total := by
    intro c d q z
    exact ⟨z, congrArg Except.ok (Prod.ext (Subtype.ext (read c d q).property) rfl)⟩
  let xs := levelOneCandidates k
  let ys := levelOneSingles k
  have valid (ts : Array {c // P c}) : ∀ c ∈ ts.map Subtype.val, P c := by
    intro c hc
    obtain ⟨t, _, rfl⟩ := Array.mem_map.mp hc
    exact t.property
  have meta' : Metadata 1 k 1 2 levelOneTables levelOneCharacter ((xs ++ ys).map Subtype.val) :=
    ⟨dvd_refl _, fun c hc => (valid _ c hc).1, fun c hc => (valid _ c hc).2⟩
  let tr : ∀ c, P c → P { c with prime := 2 } := fun _ hc => Admissible.translate hc
  have ok := searchStage_isOk_of_span (p := 2) inv (presents_levelOne principal) hk
    Nat.prime_two (Subsingleton.elim _ _) meta' (full_level_span hk meta') total
    (valid (xs ++ ys)) false false tr {}
  have index : (Gamma0 1).index = 1 := by
    exact_mod_cast (CongruenceIndex.Gamma0_index' 1).trans CongruenceIndex.psi_one
  let d := finrank ℂ (cuspFormsWithCharacter k principal)
  let run (ts : Array {c // P c}) :=
    searchStage ctx reader k 2 (k / 12) d (ts.map Subtype.val) false false P (valid ts) tr {}
  have good : (run (xs ++ ys)).isOk = true := by
    dsimp only at ok
    rw [index, mul_one] at ok
    exact ok
  have found (ts : Array {c // P c}) (success : (run ts).isOk = true) :
      ∃ s x r h cache, run ts = .ok (.found s x r h, cache) := by
    cases e : run ts with
    | error => simp [e, Except.isOk, Except.toBool] at success
    | ok pair =>
      obtain ⟨stage, cache⟩ := pair
      cases stage with
      | found => exact ⟨_, _, _, _, _, rfl⟩
      | widen => exact (searchStage_final_ne_widen reader k 2 (k / 12) d _ (valid ts)
          false tr {} cache e).elim
  have complete : ∃ s x r h cache,
      searchCatalogueStage ctx reader k 2 (k / 12) d xs (fun _ => ys) false false tr none {} =
        .ok (.found s x r h, cache) := by
    by_cases first : (run xs).isOk = true
    · obtain ⟨s, x, r, h, c, e⟩ := found xs first
      refine ⟨s, x, r, h, c, ?_⟩
      unfold searchCatalogueStage
      dsimp only [StateT.run]
      unfold run at e
      rw [e]
    · obtain ⟨s, x, r, h, c, e⟩ := found (xs ++ ys) good
      cases fail : run xs with
      | ok => exact (first (by rw [fail]; rfl)).elim
      | error msg =>
        refine ⟨s, x, r, h, c, ?_⟩
        unfold searchCatalogueStage
        dsimp only [StateT.run]
        unfold run at fail e
        rw [fail]
        simp only [Bool.false_or, decide_eq_false (show ¬ k < 3 by omega), Bool.false_eq_true,
          ite_false]
        rw [e]
  obtain ⟨s, x, r, h, c, e⟩ := complete
  unfold selectLevelOne findLevelOne
  dsimp only [StateT.run]
  rw [e]
  exact ⟨_, rfl⟩

/-- The single-tier fast path succeeds, with the same ordered output for either flag. -/
theorem basis_isOk_fullLevel {k : ℕ} (hk : 3 ≤ k) (inv : InvertsPivots 1)
    (mode prefer : Bool) : (basis 1 k 1 mode prefer).isOk = true := by
  let d := finrank ℂ (cuspFormsWithCharacter k principal)
  by_cases zero : d = 0
  · rw [basis_of_finrank_zero (isConrey_levelOne principal) (by decide) (by decide)
      (by decide) (by omega) zero]
    rfl
  obtain ⟨b, run⟩ := ordinary_levelOne_found hk inv (levelOneColumnFor k)
  have dim : CharacterDimension.levelOneCuspDim k = d :=
    (finrank_character_level_one _ _ (by omega : 2 ≤ k)).symm
  have selected := levelOne_selected (by omega : 2 ≤ k) zero dim _ run
  rw [basis_levelOne_flags (by omega) (dimension_eq_finrank (presents_levelOne principal)
    (by omega)) selected mode prefer]
  rfl

end WeightTwoCusps.Eisenstein.CuspBasis.Search
