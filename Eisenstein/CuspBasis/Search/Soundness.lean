module

public import Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search
public import Eisenstein.CuspBasis.Search.CharacterSemantics
public import Eisenstein.CuspBasis.Search.SplitBoundary
public import Eisenstein.CuspBasis.Search.Sparse
import Eisenstein.CuspBasis.Search.PrefixSoundness
public import Eisenstein.Tactic.Basis
public import Dimension.Character.CharacterSturm
import Dimension.Gamma_0.Index
import all Eisenstein.CuspBasis.Search.Fourier

/-! # Basis certificates for the native sparse product expressions -/

@[expose] public noncomputable section

open UpperHalfPlane Module CongruenceSubgroup

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The input character corresponding to a numeric label in the native interface. -/
def IsConrey {N : ℕ} [NeZero N] (a : ℕ) (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ chars c, lookupTarget N a = .ok (chars, c) ∧ c.Presents χ

theorem basis_ok_finrank {N k a : ℕ} [NeZero N] {translate prefer : Bool} {b : BasisData}
    {χ : DirichletCharacter ℂ N} (hχ : IsConrey a χ) (run : basis N k a translate prefer = .ok b) :
    finrank ℂ (cuspFormsWithCharacter k χ) = b.coordinates.size := by
  obtain ⟨_, hk, _, _, _, _, chars, c, h, hd⟩ := basis_ok_parameters run
  obtain ⟨_, _, h', hc⟩ := hχ
  cases h.symm.trans h'
  exact Except.ok.inj ((dimension_eq_finrank hc hk).symm.trans hd)

/-- Read an Eisenstein factor with its weighted-divisor character first. Weight zero
denotes the constant one, so that a column can represent one weight-`k` series. -/
def factorFunction (chars : (l : Label) → DirichletCharacter ℂ l.1) (f : Factor) : ℍ → ℂ :=
  if f.weight = 0 then 1 else if ha : f.alpha.1 = 0 then 0 else if hb : f.beta.1 = 0 then 0 else
    letI : NeZero f.alpha.1 := ⟨ha⟩
    letI : NeZero f.beta.1 := ⟨hb⟩
    productFactor f.weight.toPNat' (chars f.alpha) (chars f.beta) f.dilation.toPNat'

@[simp] theorem factorFunction_unit (chars : (l : Label) → DirichletCharacter ℂ l.1) :
    factorFunction chars Factor.unit = 1 := rfl

def ProductColumn.toFunction (c : ProductColumn) (k : ℕ)
    (chars : (l : Label) → DirichletCharacter ℂ l.1) : ℍ → ℂ :=
  productColumn k c.prime.toPNat' (factorFunction chars c.factors.left)
    (factorFunction chars c.factors.right)

/-- The unshifted single-series column denotes the factor with its original normalization. -/
@[simp] theorem ProductColumn.toFunction_single (f : Factor)
    (chars : (l : Label) → DirichletCharacter ℂ l.1) :
    (ProductColumn.mk 1 ⟨f, Factor.unit⟩).toFunction f.weight chars = factorFunction chars f := by
  change productColumn f.weight 1 (factorFunction chars f) (factorFunction chars Factor.unit) = _
  rw [factorFunction_unit, productColumn_one, mul_one]

/-- Interpret a returned column, including its one-based sparse indices and its chosen
complex embedding. The default value handles malformed data outside the native interface. -/
def BasisData.form (b : BasisData) (chars : (l : Label) → DirichletCharacter ℂ l.1)
    (j : Fin b.coordinates.size) : ℍ → ℂ :=
  if hm : b.fieldOrder = 0 then 0 else
    letI : NeZero b.fieldOrder := ⟨hm⟩
    productCombination (b.coordinates[j].toList.map fun (id, s) ↦
      (cyclotomicValue b.fieldOrder s, readProduct b.products (·.toFunction b.weight chars) id))

/-- A basis certificate identifies each vector with the returned expression in its original
position. This implies both linear independence and spanning over `ℂ`. -/
def BasisData.IsBasis {N : ℕ} (b : BasisData) (k : ℕ) (χ : DirichletCharacter ℂ N)
    (chars : (l : Label) → DirichletCharacter ℂ l.1) : Prop :=
  ∃ B : Basis (Fin b.coordinates.size) ℂ (cuspFormsWithCharacter k χ),
    ∀ j, ((B j).val : ℍ → ℂ) = b.form chars j

/-- All successful empty results are bases of the indicated character space. -/
theorem basis_ok_empty {N k a : ℕ} [NeZero N] {translate prefer : Bool} {b : BasisData}
    {χ : DirichletCharacter ℂ N} (hχ : IsConrey a χ) (run : basis N k a translate prefer = .ok b)
    (empty : b.coordinates.size = 0) (chars : (l : Label) → DirichletCharacter ℂ l.1) :
    b.IsBasis k χ chars := by
  let B := emptyCuspBasis ((basis_ok_finrank hχ run).trans empty)
  exact ⟨B.reindex (finCongr empty.symm), fun j ↦ Fin.elim0 (Fin.cast empty j)⟩

private abbrev coeffMap {N k : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (i : ℕ) :
    modFormCharSpace (k : ℤ) χ.toUnitHom →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff i).comp ((TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) (k : ℤ)).comp
    (modFormCharSpace (k : ℤ) χ.toUnitHom).subtype)

private abbrev prefixMap {N k : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (h : ℕ) :
    modFormCharSpace (k : ℤ) χ.toUnitHom →ₗ[ℂ] (Fin h → ℂ) :=
  LinearMap.pi (fun i ↦ coeffMap χ i.val)

private theorem prefixMap_apply {N k h : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (F : modFormCharSpace (k : ℤ) χ.toUnitHom) (i : Fin h) :
    prefixMap χ h F i = (qExpansion 1 F.val).coeff i.val := by
  simp only [prefixMap, LinearMap.pi_apply, coeffMap, LinearMap.comp_apply,
    Submodule.subtype_apply, TauCeti.ModularForm.qExpansionLinearMap_apply]

/-- Interpretation of the individual product columns at the search precision. -/
structure ModelsColumns {N k : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (b : BasisData)
    (chars : (l : Label) → DirichletCharacter ℂ l.1) (tables : Tables) [NeZero b.fieldOrder]
    (p : ℕ+) (hp : (p : ℕ).Prime) where
  F : ProductColumn → modFormCharSpace (k : ℤ) χ.toUnitHom
  form (c) (hc : c ∈ b.products) : ((F c).val : ℍ → ℂ) = c.toFunction b.weight chars
  ordinary (c) (hc : c ∈ b.products) (degree : ℕ) (i : Fin (degree + 1)) :
    cyclotomicValue b.fieldOrder
      (columnReference (.ofOrder b.fieldOrder tables) c degree 1)[i.val]! =
      (qExpansion 1 (F c).val).coeff i.val
  hecke (c) (hc : c ∈ b.products) (i : Fin (b.sturmBound + 1)) :
    cyclotomicValue b.fieldOrder
      (columnReference (.ofOrder b.fieldOrder tables) c b.sturmBound p)[i.val]! =
      (qExpansion 1 (splitHeckeColumn hp (F c)).val).coeff i.val

namespace ModelsColumns

variable {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {b : BasisData} [NeZero b.fieldOrder]
  {chars : (l : Label) → DirichletCharacter ℂ l.1} {tables : Tables} {p : ℕ+} {hp : (p : ℕ).Prime}
  (model : ModelsColumns (k := k) χ b chars tables p hp)

include model

private theorem sparse_form (j : Fin b.coordinates.size) :
    ((sparseValue b.fieldOrder b.products model.F b.coordinates[j]).val : ℍ → ℂ) =
      b.form chars j := by
  rw [BasisData.form, dite_eq_right (NeZero.ne b.fieldOrder)]
  exact sparseValue_coe b.products model.F _ model.form _

/-- Read a prefix at any precision, including a shorter window of already computed columns. -/
theorem firstCoeffs (j : Fin b.coordinates.size) {count degree : ℕ} (hc : count ≤ degree + 1) :
    let rows := referenceRows (.ofOrder b.fieldOrder tables) b.products b.coordinates degree
    first_coeffs count (b.form chars j) =
      (rows[j.val]!.extract 0 count).toList.map (cyclotomicValue b.fieldOrder) := by
  let col := fun c ↦ columnReference (.ofOrder b.fieldOrder tables) c degree 1
  let row :=
    coordinatePrefix (.ofOrder b.fieldOrder) (degree + 1) (b.products.map col) b.coordinates[j]
  have spec := coordinatePrefix_spec b.products col model.F (prefixMap (k := k) χ (degree + 1))
    (by simp [col]) (fun c hm i ↦ (model.ordinary c hm degree i).trans (prefixMap_apply ..).symm)
    b.coordinates[j]
  have len : row.size = degree + 1 := spec.1
  dsimp only [referenceRows]
  simp only [getElem!_pos, Array.size_map, j.isLt, Array.getElem_map]
  change first_coeffs count _ = (row.extract 0 count).toList.map _
  apply List.ext_getElem
  · simp [len, Nat.min_eq_left hc]
  · intro n hn _
    have small : n < count := by simpa using hn
    let i : Fin (degree+1) := ⟨n, lt_of_lt_of_le small hc⟩
    have e := (spec.2 i).trans (prefixMap_apply ..)
    rw [model.sparse_form] at e
    have inRow : n < row.size := len ▸ i.isLt
    simp only [first_coeffs_getElem count _ n hn, List.getElem_map, Array.getElem_toList,
      Array.getElem_extract, Nat.zero_add]
    change (qExpansion 1 (b.form chars j)).coeff n = cyclotomicValue b.fieldOrder row[n]
    exact e.symm.trans (congrArg (cyclotomicValue _) (getElem!_pos row n inRow))

end ModelsColumns

set_option maxHeartbeats 2000000 in
-- Elaborating the certificate compares sparse combinations in the cusp and modular form spaces.
theorem basis_of_certificate {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {b : BasisData} [NeZero b.fieldOrder] (hk : 0 < k) (hw : b.weight = k)
    (bound : b.sturmBound = k * (Gamma0 N).index / 12)
    (dim : finrank ℂ (cuspFormsWithCharacter k χ) = b.coordinates.size)
    {chars : (l : Label) → DirichletCharacter ℂ l.1} {tables : Tables}
    {p : ℕ+} (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (model : ModelsColumns (k := k) χ b chars tables p hp)
    (cert : PrefixCertificate (.ofOrder b.fieldOrder tables) b.weight p b.sturmBound b.products
      b.coordinates b.pivotRows) : b.IsBasis k χ chars := by
  let ctx := FourierContext.ofOrder b.fieldOrder tables
  let h := b.sturmBound + 1
  let L := prefixMap (k := k) χ h
  let C := cuspToModFormCharSpace (k : ℤ) χ.toUnitHom
  let S := LinearMap.range (L.comp C)
  let col (c) := columnReference ctx c b.sturmBound 1
  let v (j : Fin b.coordinates.size) :=
    coordinatePrefix ctx.field h (b.products.map col) b.coordinates[j]
  let F (j : Fin b.coordinates.size) := sparseValue b.fieldOrder b.products model.F b.coordinates[j]
  have entry (j) (i : Fin h) : cyclotomicValue b.fieldOrder (v j)[i.val]! = L (F j) i :=
    (coordinatePrefix_spec b.products col model.F L (by simp [col, h])
      (fun c hc i ↦ (model.ordinary c hc _ i).trans (prefixMap_apply ..).symm) b.coordinates[j]).2 i
  have source (w) (hw' : DifferenceSource ctx b.weight p b.sturmBound b.products w) :
      RowIn b.fieldOrder h S w := by
    obtain ⟨c, hc, rfl⟩ := hw'
    refine ⟨by simp [differenceRow, h], ?_⟩
    obtain ⟨g, hg⟩ := splitHeckeDifference_mem_range hp hs hk (model.F c)
    refine ⟨g, ?_⟩
    change L (C g) = _
    rw [show C g = _ from hg, map_sub, map_smul]
    ext i
    have hi : i.val < b.sturmBound + 1 := i.isLt
    have ho := model.ordinary c hc _ i
    have ht := model.hecke c hc i
    simp only [getElem!_pos, columnReference_size, hi] at ho ht
    change L (splitHeckeColumn hp (model.F c)) i -
      (1 + ((p : ℕ) : ℂ) ^ (k-1)) * L (model.F c) i = _
    rw [show L (splitHeckeColumn hp (model.F c)) i = _ from prefixMap_apply ..,
      show L (model.F c) i = _ from prefixMap_apply .., ← ht, ← ho]
    simp [differenceRow, getElem!_pos, columnReference_size, hi, eval_addVal, Poly.val_scale,
      hw, ctx]
    ring
  have forms (j) : ((F j).val : ℍ → ℂ) = b.form chars j := by
    rw [BasisData.form, dite_eq_right (NeZero.ne b.fieldOrder)]
    exact sparseValue_coe b.products model.F _ model.form _
  have cusps (j) : ∃ g : cuspFormsWithCharacter k χ, (g.val : ℍ → ℂ) = b.form chars j := by
    obtain ⟨g, hg⟩ := (cert.sound source j).1.2
    have eq : C g = F j := by
      apply sub_eq_zero.mp
      apply CharacterDimension.eq_zero_of_character_sturm
      intro n hn
      let i : Fin h := ⟨n, by dsimp [h]; omega⟩
      have e := (congrFun hg i).trans (entry j i)
      change L (C g) i = L (F j) i at e
      change (qExpansion 1 ((C g - F j).val)).coeff i.val = 0
      rw [← prefixMap_apply, map_sub, Pi.sub_apply, sub_eq_zero]
      exact e
    refine ⟨g, ?_⟩
    simpa only [C, coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] using
      (congrArg (fun G : modFormCharSpace (k : ℤ) χ.toUnitHom ↦ (G.val : ℍ → ℂ))
        eq).trans (forms j)
  let rows (i : Fin b.coordinates.size) := b.pivotRows[i.val]!
  have piv (i j : Fin b.coordinates.size) :
      (qExpansion 1 (b.form chars j)).coeff (rows i) = (1 : Matrix _ _ ℂ) i j := by
    obtain ⟨hb, he⟩ := (cert.sound source j).2 i
    let t : Fin h := ⟨rows i, by dsimp [rows, h]; omega⟩
    rw [← forms j, show rows i = t.val from rfl, ← prefixMap_apply, ← entry j t]
    change cyclotomicValue b.fieldOrder (v j)[rows i]! = _
    rw [show cyclotomicValue b.fieldOrder (v j)[rows i]! = _ from he]
    by_cases e : i = j <;> simp [e, Matrix.one_apply]
  have dual (i j : Fin b.coordinates.size) :
      ∑ t, (1 : Matrix _ _ ℂ) i t * (qExpansion 1 (b.form chars j)).coeff (rows t) =
        (1 : Matrix _ _ ℂ) i j := by simp only [piv, ← Matrix.mul_apply, one_mul]
  exact ⟨productBasisOfDual _ rows 1 cusps dual dim, productBasisOfDual_apply _ _ _ _ _ _⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
