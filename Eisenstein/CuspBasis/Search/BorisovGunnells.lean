module

public import Eisenstein.CuspBasis.Search.ToricSturm
import Eisenstein.CuspBasis.Search.ToricRows
import Eisenstein.CuspBasis.Search.ToricPeriod
import Eisenstein.CuspBasis.Search.ToricHeckeRelations
import Eisenstein.CuspBasis.Search.ToricHeckePeriod
import Eisenstein.CuspBasis.Search.ToricHeckeSum
import all Eisenstein.CuspBasis.Search.ToricCoverage
import all Eisenstein.CuspBasis.Search.ToricSturm
import all Eisenstein.CuspBasis.Search.SturmSpan
import all Eisenstein.CuspBasis.Search.Soundness
import all Eisenstein.CuspBasis.Search.SplitCusp

/-! # The Borisov–Gunnells spanning theorem

We prove Theorem 5.10 of Borisov and Gunnells,
[Toric modular forms of higher weight](https://arxiv.org/abs/math/0203242).
For a normalized newform, the sum of symmetrized Manin periods is the
Fourier coefficient times a fixed nonzero period. Reindexing this sum puts
the coefficient sequence in the span of toric singles and pairs. The weight
projection recovers a holomorphic expansion. Level raising and character
projection then give spanning for the executable catalogue.
-/

public noncomputable section
open CongruenceSubgroup UpperHalfPlane HeckeRing.GL2
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Borisov–Gunnells, Theorem 5.10, specialized to a newform at its native level. -/
theorem borisovGunnells_newform_toric {M : ℕ} [NeZero M] {k : ℤ}
    (hk : 3 ≤ k) (g : Newform M k) : ToricExpansion (CuspForm.toModularFormₗ g.toCuspForm) := by
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, k = ((w + 2 : ℕ) : ℤ) := ⟨(k - 2).toNat, by omega⟩
  have hw : ((w + 2 : ℕ) : ℤ) = (w : ℤ) + 2 := by push_cast; rfl
  let R := toricManinPeriod hw g.toCuspForm
  have nonzero : R 0 1 ≠ 0 := toricManinPeriod_ne_zero hw hk g
  obtain ⟨c, hc⟩ := toricManinPeriod_expansion hw g.toCuspForm
  let S := toricRows M (w + 2)
  have mem := toricHeckeSum_mem w R c hc (toricManinPeriod_swap hw g.toCuspForm)
    (toricManinPeriod_even hw g.toCuspForm) (toricManinPeriod_triangle hw g.toCuspForm)
    S (fun v _ => toricRows_single (by omega) v) toricRows_pair
  apply toricExpansion_of_rows (by omega)
  convert S.smul_mem (R 0 1)⁻¹ mem using 1
  funext n
  change (qExpansion 1 g.toCuspForm).coeff n =
    (R 0 1)⁻¹ * ∑ p ∈ reducedHeckeMatrices n, toricManinPeriod hw g.toCuspForm p.2.2.1 p.2.2.2
  rw [sum_toricManinPeriod hw g, inv_mul_cancel_left₀ nonzero]

theorem newformToricSpanning_of_weight (N : ℕ) {k : ℤ} (hk : 3 ≤ k) :
    NewformToricSpanning N k :=
  fun _ _ _ g => borisovGunnells_newform_toric hk g

/-- Every cusp form of weight at least three is an ordinary combination of primitive
single series and complementary-character products of its own level. -/
theorem cusp_mem_primitive_ordinary_span {N : ℕ} [NeZero N] {k : ℤ} (hk : 3 ≤ k)
    {χ : (ZMod N)ˣ →* ℂˣ} (f : cuspFormCharSpace k χ) :
    (cuspToModFormCharSpace k χ f).val ∈
      Submodule.span ℂ (singleProductGenerators (primitiveCharacterFactors (N := N)) k χ) :=
  cusp_mem_ordinary_span_of_newform_toric (N := N) (k := k)
    (newformToricSpanning_of_weight N hk) f

/-- The full-level ordinary catalogue contains the entire cusp space at every weight
at least three. -/
theorem cusp_mem_levelOneOrdinarySpan {k : ℕ} (hk : 3 ≤ k)
    {χ : (ZMod 1)ˣ →* ℂˣ} (f : cuspFormCharSpace (k : ℤ) χ)
    (chars : (l : Label) → DirichletCharacter ℂ l.1) :
    ((cuspToModFormCharSpace k χ f).val : ℍ → ℂ) ∈ levelOneOrdinarySpan chars k :=
  mem_levelOneOrdinarySpan_of_newforms k (newformToricSpanning_of_weight 1 (by exact_mod_cast hk))
    f chars

/-- At a split prime, the Hecke differences of the final ordinary space fill exactly the
cuspidal subspace, provided the actual primitive tables cover the characters. -/
theorem map_finalOrdinarySpace {N m k : ℕ} [NeZero N] [NeZero m] {p : ℕ+}
    {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m) (hk : 3 ≤ k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) :
    (finalOrdinarySpace k m p cat target χ).map (splitHeckeDifference hp) =
      LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom) :=
  map_finalOrdinarySpace_of_newforms (newformToricSpanning_of_weight N (by exact_mod_cast hk))
    coverage present order hk hp hs

/-- If the primitive character tables cover their advertised labels, the exact ordinary
arrays at the final field tier contain all cuspidal Sturm prefixes. -/
theorem cusp_sturm_le_finalOrdinaryColumns {N k m : ℕ} [NeZero N] [NeZero m]
    {p : ℕ+} {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m) (hk : 3 ≤ k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) :
    let cols := finalOrdinaryColumns N k m p cat target
    let d := k * (Gamma0 N).index / 12
    (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map (sturmPrefixMap k χ) ≤
      Submodule.span ℂ (Set.range fun i : Fin cols.size => fun n : Fin (d + 1) =>
        cyclotomicValue m (columnReference (.ofOrder m cat.tables) cols[i] d 1)[n.val]!) :=
  cusp_sturm_le_finalOrdinaryColumns_of_newforms
    (newformToricSpanning_of_weight N (by exact_mod_cast hk)) coverage present order hk hp hs

/-- A single choice of coordinates in the exhaustive ordinary catalogue computes every
Fourier coefficient of a given cusp form. The coordinates are fixed at Sturm precision
and work for every subsequent call to the column evaluator, at any precision. -/
theorem exists_finalOrdinaryCoordinates {N k m : ℕ} [NeZero N] [NeZero m]
    {p : ℕ+} {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m) (hk : 3 ≤ k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (f : cuspFormCharSpace (k : ℤ) χ.toUnitHom) :
    let cols := finalOrdinaryColumns N k m p cat target
    ∃ z : Fin cols.size → ℂ, ∀ degree (n : Fin (degree + 1)),
      (qExpansion 1 (cuspToModFormCharSpace k χ.toUnitHom f).val).coeff n.val =
        ∑ i, z i * cyclotomicValue m
          (columnReference (.ofOrder m cat.tables) cols[i] degree 1)[n.val]! := by
  let cols := finalOrdinaryColumns N k m p cat target
  let b : BasisData := ⟨N, k, target.label.2, k * (Gamma0 N).index / 12, m, cols, #[], #[]⟩
  let _ : NeZero b.fieldOrder := (inferInstance : NeZero m)
  let model := modelsOfMetadata (b := b) (k := k) present (by omega) rfl hp hs
    (finalOrdinaryColumns_metadata order)
  let F (i : Fin cols.size) := model.F cols[i]
  have mem : cuspToModFormCharSpace k χ.toUnitHom f ∈ Submodule.span ℂ (Set.range F) :=
    model.ordinary_span_sturm_iff.mp
      (cusp_sturm_le_finalOrdinaryColumns coverage present order hk hp hs) ⟨f, rfl⟩
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp mem
  refine ⟨z, fun degree n => ?_⟩
  have eq := congrArg (prefixMap (k := k) χ (degree + 1)) hz
  simp only [map_sum, map_smul] at eq
  have entry := congrFun eq n
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prefixMap_apply] at entry
  rw [← entry]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (z i * ·) (model.ordinary _ (Array.getElem_mem i.isLt) degree n).symm

/-- The split differences of all the final ordinary columns, as evaluated by the search,
span exactly the cusp prefixes at the inclusive Sturm bound. -/
theorem cusp_sturm_eq_finalDifferences {N k m : ℕ} [NeZero N] [NeZero m]
    {p : ℕ+} {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m) (hk : 3 ≤ k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) :
    let cols := finalOrdinaryColumns N k m p cat target
    let d := k * (Gamma0 N).index / 12
    let ctx := FourierContext.ofOrder m cat.tables
    (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map (sturmPrefixMap k χ) =
      Submodule.span ℂ (Set.range fun i : Fin cols.size => fun n : Fin (d + 1) =>
        cyclotomicValue m (differenceRow k p (columnReference ctx cols[i] d p)
          (columnReference ctx cols[i] d 1))[n.val]!) := by
  let cols := finalOrdinaryColumns N k m p cat target
  let d := k * (Gamma0 N).index / 12
  let b : BasisData := ⟨N, k, target.label.2, d, m, cols, #[], #[]⟩
  let _ : NeZero b.fieldOrder := (inferInstance : NeZero m)
  let model := modelsOfMetadata (b := b) (k := k) present (by omega) rfl hp hs
    (finalOrdinaryColumns_metadata order)
  have cover := model.ordinary_span_sturm_iff.mp
    (cusp_sturm_le_finalOrdinaryColumns coverage present order hk hp hs)
  have e := map_products_of_cusp_le hp hs hk _ cover
  rw [← e, Submodule.map_span, ← Set.range_comp, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i n
  have hc := Array.getElem_mem (xs := b.products) i.isLt
  have ho := model.ordinary _ hc d n
  have ht := model.hecke _ hc n
  have hi : n.val < d + 1 := n.isLt
  change (sturmPrefixMap k χ) (splitHeckeColumn hp (model.F b.products[i.val]) -
    (1 + ((p : ℕ) : ℂ) ^ (k-1)) • model.F b.products[i.val]) n = _
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
  simp only [sturmPrefixMap, prefixMap_apply, smul_eq_mul]
  rw [← ht, ← ho]
  simp [differenceRow, getElem!_pos, columnReference_size, hi, eval_addVal, Poly.val_scale,
    b, cols, d, Fin.getElem_fin]
  ring

/-- The rank required from row elimination is the mathematical dimension of the
target character cusp space. -/
theorem finrank_finalDifferences {N k m : ℕ} [NeZero N] [NeZero m]
    {p : ℕ+} {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m) (hk : 3 ≤ k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) :
    let cols := finalOrdinaryColumns N k m p cat target
    let d := k * (Gamma0 N).index / 12
    let ctx := FourierContext.ofOrder m cat.tables
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i : Fin cols.size =>
      fun n : Fin (d + 1) => cyclotomicValue m (differenceRow k p
        (columnReference ctx cols[i] d p) (columnReference ctx cols[i] d 1))[n.val]!)) =
      Module.finrank ℂ (cuspFormCharSpace (k : ℤ) χ.toUnitHom) := by
  dsimp only
  rw [← cusp_sturm_eq_finalDifferences coverage present order hk hp hs, ← LinearMap.range_comp]
  exact LinearMap.finrank_range_of_inj (sturmPrefixMap_injective.comp
    (cuspToModFormCharSpace_injective _ _))

end WeightTwoCusps.Eisenstein.CuspBasis.Search
