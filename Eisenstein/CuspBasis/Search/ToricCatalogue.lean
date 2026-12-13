module

public import Eisenstein.CuspBasis.Search.CharacterPhase
public import Eisenstein.CuspBasis.Search.Candidates
public import Eisenstein.CuspBasis.Search.Soundness
public import Eisenstein.CuspBasis.Search.ToricSpan
import all Eisenstein.CuspBasis.Search.ToricSpan
import all Eisenstein.CuspBasis.Search.ToricFactors
import all Eisenstein.CuspBasis.Search.ToricProjection
import Eisenstein.WeightOneHecke
import all Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.Soundness

/-! # Ordinary spans in the final candidate arrays -/

public noncomputable section

open UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Functions represented by the two exhaustive ordinary arrays at the final field order. -/
def finalOrdinaryFunctions (N k m p : ℕ) (cat : PrimitiveCatalogue) (target : Character) :
    Set (ℍ → ℂ) :=
  {F | ∃ c : ProductColumn,
    (c ∈ (singleCandidates N k m p cat target).map Subtype.val ∨
      c ∈ (exhaustivePairs N k m p cat target).map Subtype.val) ∧
    F = c.toFunction k (tableCharacter cat.tables)}

/-- Data checked individually for an ordinary factor at the final field tier. -/
structure CatalogueFactor (N m : ℕ) (cat : PrimitiveCatalogue) (f : Factor) : Prop where
  laws : FactorLaws N cat.tables f
  alpha_mem : f.alpha ∈ cat.labels
  beta_mem : f.beta ∈ cat.labels
  alpha_laws : LabelLaws m f.alpha cat.tables[f.alpha]!
  beta_laws : LabelLaws m f.beta cat.tables[f.beta]!

namespace CatalogueFactor

variable {N m k p : ℕ} [NeZero N] [NeZero m] {cat : PrimitiveCatalogue}
  {target : Character} {χ : DirichletCharacter ℂ N} {f g : Factor}

/-- The induced nebentypus of one pair of primitive labels. -/
abbrev character (hf : CatalogueFactor N m cat f) : DirichletCharacter ℂ N :=
  tableFactorCharacter cat.tables f (dvd_of_mul_left_dvd hf.laws.2.2.1)

theorem single_mem (hf : CatalogueFactor N m cat f)
    (present : target.Presents χ) (order : target.order ∣ m)
    (principal : LabelLaws m (1, 1) cat.tables[(1, 1)]!)
    (hk : 3 ≤ k) (hw : f.weight = k) (matchχ : hf.character = χ) :
    factorFunction (tableCharacter cat.tables) f ∈ finalOrdinaryFunctions N k m p cat target := by
  have hunit : FactorLaws N cat.tables Factor.unit := by
    refine ⟨Or.inr rfl, by decide, by simp [Factor.unit], ?_⟩
    simp [Factor.unit, principal.principal_exponent, Nat.ModEq]
  have l (a) (ha : a ∈ (singleColumn f).labels) : LabelLaws m a cat.tables[a]! := by
    simp only [singleColumn, ProductColumn.labels, Factor.unit, List.mem_cons,
      List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    exacts [hf.alpha_laws, hf.beta_laws, principal, principal]
  have uχ : tableFactorCharacter cat.tables Factor.unit (dvd_of_mul_left_dvd hunit.2.2.1) = 1 := by
    change (tableCharacter cat.tables (1,1)).changeLevel (one_dvd N) *
      (tableCharacter cat.tables (1,1)).changeLevel (one_dvd N) = 1
    rw [(tableCharacter cat.tables (1,1)).level_one' rfl]
    simp [DirichletCharacter.changeLevel_one]
  have hprod := (productLaws_iff_character (k := k) (p := p) present order (singleColumn f) l
    (by simp [singleColumn, Factor.unit, hw]) (Or.inl rfl) hf.laws hunit).mpr
      (by change hf.character * tableFactorCharacter _ Factor.unit _ = χ
          rw [uχ, mul_one, matchχ])
  refine ⟨singleColumn f, .inl ((mem_singleCandidates_iff (NeZero.ne N) ..).mpr
    ⟨hk, ⟨l, hprod⟩, f, rfl, hw, hf.alpha_mem, hf.beta_mem⟩), ?_⟩
  subst k
  exact (ProductColumn.toFunction_single f _).symm

private theorem orderedPair_mem (hf : CatalogueFactor N m cat f) (hg : CatalogueFactor N m cat g)
    (present : target.Presents χ) (order : target.order ∣ m) (hk : 3 ≤ k)
    (hw : f.weight + g.weight = k) (pos : 0 < f.weight) (sorted : f.weight ≤ g.weight)
    (cf : CanonicalFactor f) (cg : CanonicalFactor g) (matchχ : hf.character * hg.character = χ) :
    factorFunction (tableCharacter cat.tables) f * factorFunction (tableCharacter cat.tables) g ∈
      finalOrdinaryFunctions N k m p cat target := by
  let c : ProductColumn := ⟨1, f, g⟩
  have labels (a : Label) (ha : a ∈ c.labels) : a ∈ cat.labels ∧ LabelLaws m a cat.tables[a]! := by
    simp only [c, ProductColumn.labels, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    exacts [⟨hf.alpha_mem, hf.alpha_laws⟩, ⟨hf.beta_mem, hf.beta_laws⟩,
      ⟨hg.alpha_mem, hg.alpha_laws⟩, ⟨hg.beta_mem, hg.beta_laws⟩]
  have hprod := (productLaws_iff_character (p := p) present order c (fun a h => (labels a h).2)
    hw (Or.inl rfl) hf.laws hg.laws).mpr matchχ
  refine ⟨c, .inr ((mem_exhaustivePairs_iff (NeZero.ne N) ..).mpr ⟨hk,
    ⟨fun a h => (labels a h).2, hprod⟩, rfl, pos, sorted, cf, cg, fun a h => (labels a h).1⟩),
    ?_⟩
  exact (productColumn_one k _ _).symm

/-- The search enumerates both analytic factor orders by the commutativity of multiplication,
placing the smaller weight first when it constructs the actual column. -/
theorem pair_mem (hf : CatalogueFactor N m cat f) (hg : CatalogueFactor N m cat g)
    (present : target.Presents χ) (order : target.order ∣ m) (hk : 3 ≤ k)
    (hw : f.weight + g.weight = k) (pf : 0 < f.weight) (pg : 0 < g.weight)
    (cf : CanonicalFactor f) (cg : CanonicalFactor g) (matchχ : hf.character * hg.character = χ) :
    factorFunction (tableCharacter cat.tables) f * factorFunction (tableCharacter cat.tables) g ∈
      finalOrdinaryFunctions N k m p cat target := by
  rcases le_total f.weight g.weight with h | h
  · exact hf.orderedPair_mem hg present order hk hw pf h cf cg matchχ
  · rw [mul_comm]
    exact hg.orderedPair_mem hf present order hk (by rwa [Nat.add_comm]) pg h cg cf
      (by rwa [mul_comm])

end CatalogueFactor

/-- Primitive-table coverage at the final field order. This statement concerns only the
character catalogue, independently of weights, matrices, and cusp dimensions. -/
def CoversPrimitiveLabels (N m : ℕ) (cat : PrimitiveCatalogue) : Prop :=
  ∀ (f : ℕ+) (φ : DirichletCharacter ℂ (f : ℕ)), (f : ℕ) ∣ N → φ.IsPrimitive →
    ∃ a : ℕ, (f.val, a) ∈ cat.labels ∧ LabelLaws m (f.val, a) cat.tables[(f.val, a)]! ∧
      tableCharacter cat.tables (f.val, a) = φ

private theorem index_sign {m : ℕ} {ts : Tables} (f : ℕ+) (a : ℕ)
    (h : LabelLaws m (f.val, a) ts[(f.val, a)]!) (w : ℕ+)
    (par : tableCharacter ts (f.val, a) (-1) = (-1 : ℂ) ^ (w : ℕ)) :
    (if ts[(f.val, a)]!.exponent (f.val - 1) = 0 then 0 else 1) ≡ (w : ℕ) [MOD 2] := by
  have sign := h.presents.minusOne.symm.trans par
  change (-1 : ℂ) ^ (if ts[(f.val, a)]!.exponent (f.val - 1) = 0 then 0 else 1 : ℕ) =
    (-1 : ℂ) ^ (w : ℕ) at sign
  rw [neg_one_pow_eq_pow_mod_two (n := (w : ℕ))] at sign
  rcases Nat.mod_two_eq_zero_or_one (w : ℕ) with hw | hw <;>
    split_ifs at sign ⊢ <;> norm_num [Nat.ModEq, hw] at *

/-- Realize one primitive factor by canonically ordered labels in the actual catalogue.
The weight-two principal factor at dilation one vanishes and is excluded here. -/
theorem exists_catalogueFactor_of_primitive {N m : ℕ} [NeZero N] [NeZero m]
    {cat : PrimitiveCatalogue} (coverage : CoversPrimitiveLabels N m cat)
    (w f t : ℕ+) (φ : DirichletCharacter ℂ (f : ℕ)) (hp : φ.IsPrimitive)
    (par : φ (-1) = (-1 : ℂ) ^ (w : ℕ)) (level : (t : ℕ) * (f : ℕ) ∣ N)
    (keep : ¬(w = 2 ∧ f = 1 ∧ t = 1)) :
    ∃ (v : Factor) (hv : CatalogueFactor N m cat v), v.weight = w ∧ CanonicalFactor v ∧
      factorFunction (tableCharacter cat.tables) v =
        productFactor w φ (1 : DirichletCharacter ℂ 1) t ∧
      hv.character = φ.changeLevel ((dvd_mul_left ..).trans level) := by
  have fd : (f : ℕ) ∣ N := (dvd_mul_left ..).trans level
  obtain ⟨a, mem, valid, tbl⟩ := coverage f φ fd hp
  obtain ⟨b, oneMem, oneValid, _⟩ := coverage 1 (1 : DirichletCharacter ℂ 1) (one_dvd N)
    DirichletCharacter.isPrimitive_one_level_one
  obtain rfl : b = 1 := oneValid.2.2.2.2.1 rfl
  have exponent : cat.tables[(1,1)]!.exponent 0 = 0 := oneValid.principal_exponent 0
  have htable : tableCharacter cat.tables (1,1) = (1 : DirichletCharacter ℂ 1) :=
    (tableCharacter cat.tables (1,1)).level_one' rfl
  have sign := index_sign f a valid w (tbl ▸ par)
  have keepDilate : (w : ℕ) = 2 → (f : ℕ) = 1 → (t : ℕ) ≠ 1 :=
    fun hw hf ht => keep ⟨Subtype.ext hw, Subtype.ext hf, Subtype.ext ht⟩
  by_cases hw : w = 1
  · subst w
    let v : Factor := ⟨1, (1,1), (f.val,a), t⟩
    have laws : FactorLaws N cat.tables v := by
      refine ⟨Or.inl (show 0 < 1 by decide), t.pos, ?_, ?_⟩
      · simpa [v] using level
      · simpa [v, exponent] using sign
    let hv : CatalogueFactor N m cat v := ⟨laws, oneMem, mem, oneValid, valid⟩
    refine ⟨v, hv, rfl, ?_, ?_, ?_⟩
    · constructor
      · intro _
        by_cases hf : (f : ℕ) = 1
        · exact Or.inr ⟨hf.symm, le_of_eq (valid.2.2.2.2.1 hf).symm⟩
        · exact Or.inl (lt_of_le_of_ne f.pos (Ne.symm hf))
      · intro h
        norm_num [v] at h
    · have wone : Nat.toPNat' 1 = 1 := rfl
      simpa [factorFunction, v, wone, PNat.coe_toPNat', htable, tbl, f.ne_zero] using
        productFactor_one_swap (1 : DirichletCharacter ℂ 1) φ t
    · simp [CatalogueFactor.character, v, tableFactorCharacter, raisedFactorCharacter, tbl, htable,
        DirichletCharacter.changeLevel_one]
  · let v : Factor := ⟨w, (f.val,a), (1,1), t⟩
    have laws : FactorLaws N cat.tables v := by
      refine ⟨Or.inl w.pos, t.pos, ?_, ?_⟩
      · simpa [v] using level
      · simpa [v, exponent] using sign
    let hv : CatalogueFactor N m cat v := ⟨laws, mem, oneMem, valid, oneValid⟩
    refine ⟨v, hv, rfl, ?_, ?_, ?_⟩
    · exact ⟨fun h => (hw (Subtype.ext h)).elim, fun h hf _ => keepDilate h hf⟩
    · simp [factorFunction, v, PNat.coe_toPNat', htable, tbl, f.ne_zero, w.ne_zero]
    · simp [CatalogueFactor.character, v, tableFactorCharacter, raisedFactorCharacter, tbl, htable,
        DirichletCharacter.changeLevel_one]

private theorem unique_eigenspace {N : ℕ} {w : ℤ} {η ψ : (ZMod N)ˣ →* ℂˣ}
    {F : ModularForm (CongruenceSubgroup.Gamma1 N) w} (hn : F ≠ 0)
    (hη : F ∈ modFormCharSpace w η) (hψ : F ∈ modFormCharSpace w ψ) : η = ψ := by
  by_contra h
  have hle : modFormCharSpace w ψ ≤ ⨆ (a : (ZMod N)ˣ →* ℂˣ) (_ : a ≠ η), modFormCharSpace w a :=
    le_iSup₂_of_le ψ (Ne.symm h) le_rfl
  exact hn ((Submodule.disjoint_def.mp ((iSupIndep_modFormCharSpace w) η)) F hη (hle hψ))

private theorem match_eigenfactor {N m : ℕ} [NeZero N] [NeZero m] {cat : PrimitiveCatalogue}
    (coverage : CoversPrimitiveLabels N m cat) {w : ℤ} {η : (ZMod N)ˣ →* ℂˣ}
    {F : ModularForm (CongruenceSubgroup.Gamma1 N) w}
    (mem : F ∈ primitiveCharacterFactors w η) (hn : F ≠ 0) :
    ∃ (v : Factor) (hv : CatalogueFactor N m cat v), (v.weight : ℤ) = w ∧ 0 < v.weight ∧
      CanonicalFactor v ∧ factorFunction (tableCharacter cat.tables) v = (F : ℍ → ℂ) ∧
      hv.character.toUnitHom = η := by
  obtain ⟨⟨j, rfl, G, hG, rfl⟩, hη⟩ := mem
  obtain ⟨f, φ, t, prim, hpar, level, form⟩ := hG
  have keep : ¬(j = 2 ∧ f = 1 ∧ t = 1) := by
    rintro ⟨rfl, rfl, rfl⟩
    obtain rfl : φ = 1 := φ.level_one' rfl
    exact hn (DFunLike.coe_injective (form.trans weightTwoCorrection_one))
  obtain ⟨v, hv, hw, canon, func, char⟩ :=
    exists_catalogueFactor_of_primitive coverage _ _ _ φ prim hpar level keep
  refine ⟨v, hv, by exact_mod_cast hw, hw ▸ j.pos, canon, func.trans form.symm, ?_⟩
  let R := productFactorRealization (N := N) (1 : DirichletCharacter ℂ 1) φ j t
    (by simpa only [one_mul] using level)
    (by simpa only [MulChar.one_apply isUnit_one.neg, one_mul] using hpar)
    DirichletCharacter.isPrimitive_one_level_one prim
  have idR : G = R.val.val := DFunLike.ext' (form.trans R.property.symm)
  apply unique_eigenspace hn _ hη
  rw [idR, char]
  simpa only [raisedFactorCharacter, DirichletCharacter.changeLevel_one, one_mul] using
    R.val.property

private theorem eq_from_unitHom {N : ℕ} {χ ψ : DirichletCharacter ℂ N}
    (h : χ.toUnitHom = ψ.toUnitHom) : χ = ψ := by
  apply MulChar.ext
  intro u
  exact congrArg Units.val (congrArg (fun f : (ZMod N)ˣ →* ℂˣ => f u) h)

private theorem coe_cast_mul {N : ℕ} {w v z : ℤ} (h : w + v = z)
    (A : ModularForm (CongruenceSubgroup.Gamma1 N) w)
    (B : ModularForm (CongruenceSubgroup.Gamma1 N) v) :
    (((h ▸ A.mul B : ModularForm (CongruenceSubgroup.Gamma1 N) z)) : ℍ → ℂ) =
      (A : ℍ → ℂ) * (B : ℍ → ℂ) := by
  subst z
  rfl

/-- Each primitive single or complementary-character product in the target eigenspace
belongs, with its actual normalization, to the span of the executable final arrays. -/
theorem singleProductGenerators_mem_finalOrdinarySpan {N m k p : ℕ} [NeZero N] [NeZero m]
    {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m)
    (hk : 3 ≤ k) (F : ModularForm (CongruenceSubgroup.Gamma1 N) (k : ℤ))
    (hF : F ∈ singleProductGenerators (primitiveCharacterFactors (N := N)) k χ.toUnitHom) :
    (F : ℍ → ℂ) ∈ Submodule.span ℂ (finalOrdinaryFunctions N k m p cat target) := by
  by_cases zero : F = 0
  · simp [zero]
  obtain ⟨a, _, hu, _⟩ := coverage 1 (1 : DirichletCharacter ℂ 1) (one_dvd N)
    DirichletCharacter.isPrimitive_one_level_one
  obtain rfl : a = 1 := hu.2.2.2.2.1 rfl
  apply Submodule.subset_span
  rcases hF with single | ⟨w, v, weights, η, ψ, product, _, _, A, hA, B, hB, hAB⟩
  · obtain ⟨v, hv, hw, _, _, func, char⟩ := match_eigenfactor coverage single zero
    rw [← func]
    exact hv.single_mem present order hu hk (by exact_mod_cast hw) (eq_from_unitHom char)
  · have mult : (F : ℍ → ℂ) = (A : ℍ → ℂ) * (B : ℍ → ℂ) := by
      rw [← hAB]
      exact coe_cast_mul weights A B
    have An : A ≠ 0 := by
      intro e
      apply zero
      exact DFunLike.ext' (by simp [mult, e])
    have Bn : B ≠ 0 := by
      intro e
      apply zero
      exact DFunLike.ext' (by simp [mult, e])
    obtain ⟨f, hf, wf, pf, cf, funf, chf⟩ := match_eigenfactor coverage hA An
    obtain ⟨g, hg, wg, pg, cg, fung, chg⟩ := match_eigenfactor coverage hB Bn
    rw [mult, ← funf, ← fung]
    apply hf.pair_mem hg present order hk (by omega) pf pg cf cg
    apply eq_from_unitHom
    have mul : (hf.character * hg.character).toUnitHom =
        hf.character.toUnitHom * hg.character.toUnitHom := by
      ext u
      rfl
    rw [mul, chf, chg, product]

/-- Coercing a primitive single/product expansion to functions puts it in the executable
ordinary candidate span. -/
theorem mem_finalOrdinarySpan_of_primitive_span {N m k p : ℕ} [NeZero N] [NeZero m]
    {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m)
    (hk : 3 ≤ k) (F : ModularForm (CongruenceSubgroup.Gamma1 N) (k : ℤ))
    (hF : F ∈ Submodule.span ℂ
      (singleProductGenerators (primitiveCharacterFactors (N := N)) k χ.toUnitHom)) :
    (F : ℍ → ℂ) ∈ Submodule.span ℂ (finalOrdinaryFunctions N k m p cat target) := by
  let S := Submodule.span ℂ (finalOrdinaryFunctions N k m p cat target)
  exact Submodule.span_induction
    (p := fun (F : ModularForm (CongruenceSubgroup.Gamma1 N) (k : ℤ)) _ => (F : ℍ → ℂ) ∈ S)
    (fun F h => singleProductGenerators_mem_finalOrdinarySpan coverage present order hk F h)
    S.zero_mem (fun _ _ _ _ a b => S.add_mem a b) (fun r _ _ a => S.smul_mem r a)
    hF

/-- Passage from a holomorphic toric expansion to the span of the functions in the two
final ordinary candidate arrays. -/
theorem cusp_mem_finalOrdinarySpan_of_toricExpansion {N m k p : ℕ} [NeZero N] [NeZero m]
    {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m)
    (hk : 3 ≤ k) (f : cuspFormCharSpace (k : ℤ) χ.toUnitHom)
    (toric : ToricExpansion (cuspToModFormCharSpace k χ.toUnitHom f).val) :
    ((cuspToModFormCharSpace k χ.toUnitHom f).val : ℍ → ℂ) ∈
      Submodule.span ℂ (finalOrdinaryFunctions N k m p cat target) :=
  mem_finalOrdinarySpan_of_primitive_span coverage present order hk _
    (cusp_mem_ordinary_span_of_toricExpansion f toric)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
