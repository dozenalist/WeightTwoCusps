module

public import Eisenstein.CuspBasis.Search.BorisovGunnells
import all Eisenstein.CuspBasis.Search.SplitCusp
import all Eisenstein.CuspBasis.Search.SturmSpan
import all Eisenstein.CuspBasis.Search.Soundness
import all Eisenstein.CuspBasis.Search.ToricSturm

/-! Spanning after dependent ordinary columns have been discarded at Sturm precision. -/

public noncomputable section
open CongruenceSubgroup UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Complex ordinary Sturm columns for a family of candidates. -/
def ordinaryColumnSpan (m : ℕ) [NeZero m] (tables : Tables) (d : ℕ)
    (cols : Array ProductColumn) : Submodule ℂ (Fin (d + 1) → ℂ) :=
  Submodule.span ℂ (Set.range fun i : Fin cols.size => fun n : Fin (d + 1) =>
    cyclotomicValue m (columnReference (.ofOrder m tables) cols[i] d 1)[n.val]!)

/-- The same columns after taking the split Hecke difference. -/
def differenceColumnSpan (m : ℕ) [NeZero m] (tables : Tables) (d k p : ℕ)
    (cols : Array ProductColumn) : Submodule ℂ (Fin (d + 1) → ℂ) :=
  let ctx := FourierContext.ofOrder m tables
  Submodule.span ℂ (Set.range fun i : Fin cols.size => fun n : Fin (d + 1) =>
    cyclotomicValue m (differenceRow k p (columnReference ctx cols[i] d p)
      (columnReference ctx cols[i] d 1))[n.val]!)

/-- An ordinary spanning family remains sufficient after a Sturm-rank pruning step. -/
theorem differenceColumnSpan_eq_cusp {N k m : ℕ} [NeZero N] [NeZero m]
    {p : ℕ+} {ts : Tables} {target : Character} {χ : DirichletCharacter ℂ N}
    (present : target.Presents χ) (hk : 3 ≤ k) (hp : (p : ℕ).Prime)
    (hs : ((p : ℕ) : ZMod N) = 1) {kept : Array ProductColumn}
    (meta' : Metadata N k m p ts target kept)
    (spans : (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map
      (sturmPrefixMap k χ) ≤ ordinaryColumnSpan m ts (k * (Gamma0 N).index / 12) kept) :
    differenceColumnSpan m ts (k * (Gamma0 N).index / 12) k p kept =
      (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map (sturmPrefixMap k χ) := by
  let d := k * (Gamma0 N).index / 12
  let b : BasisData := ⟨N, k, target.label.2, d, m, kept, #[], #[]⟩
  let _ : NeZero b.fieldOrder := (inferInstance : NeZero m)
  let model := modelsOfMetadata (b := b) (k := k) present (by omega) rfl hp hs meta'
  have cover := model.ordinary_span_sturm_iff.mp spans
  have e := map_products_of_cusp_le hp hs hk _ cover
  symm
  rw [← e, Submodule.map_span, ← Set.range_comp, Submodule.map_span, ← Set.range_comp]
  unfold differenceColumnSpan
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
    b, d, Fin.getElem_fin]
  ring

/-- Pruning the exhaustive catalogue by linear dependence at Sturm precision
preserves the entire cuspidal image under the split Hecke difference. -/
theorem retainedDifferences_eq_cusp {N k m : ℕ} [NeZero N] [NeZero m]
    {p : ℕ+} {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m) (hk : 3 ≤ k) (hp : (p : ℕ).Prime)
    (hs : ((p : ℕ) : ZMod N) = 1) (kept : Array ProductColumn)
    (mem : ∀ c ∈ kept, c ∈ finalOrdinaryColumns N k m p cat target)
    (spans : let d := k * (Gamma0 N).index / 12
      ordinaryColumnSpan m cat.tables d (finalOrdinaryColumns N k m p cat target) ≤
        ordinaryColumnSpan m cat.tables d kept) :
    differenceColumnSpan m cat.tables (k * (Gamma0 N).index / 12) k p kept =
      (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map (sturmPrefixMap k χ) := by
  have full := finalOrdinaryColumns_metadata (N := N) (k := k) (p := p) (cat := cat) order
  have meta' : Metadata N k m p cat.tables target kept :=
    ⟨order, fun c hc => full.2.1 c (mem c hc), fun c hc => full.2.2 c (mem c hc)⟩
  exact differenceColumnSpan_eq_cusp present hk hp hs meta'
    ((cusp_sturm_le_finalOrdinaryColumns coverage present order hk hp hs).trans spans)

/-- These are the two facts needed by the target and coordinate loops: the
differences have the requested rank, and are representable by retained columns. -/
theorem retainedDifferences_rank_and_le {N k m : ℕ} [NeZero N] [NeZero m]
    {p : ℕ+} {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (coverage : CoversPrimitiveLabels N m cat) (present : target.Presents χ)
    (order : target.order ∣ m) (hk : 3 ≤ k) (hp : (p : ℕ).Prime)
    (hs : ((p : ℕ) : ZMod N) = 1) (kept : Array ProductColumn)
    (mem : ∀ c ∈ kept, c ∈ finalOrdinaryColumns N k m p cat target)
    (spans : let d := k * (Gamma0 N).index / 12
      ordinaryColumnSpan m cat.tables d (finalOrdinaryColumns N k m p cat target) ≤
        ordinaryColumnSpan m cat.tables d kept) :
    let d := k * (Gamma0 N).index / 12
    let D := differenceColumnSpan m cat.tables d k p kept
    Module.finrank ℂ D = Module.finrank ℂ (cuspFormCharSpace (k : ℤ) χ.toUnitHom) ∧
      D ≤ ordinaryColumnSpan m cat.tables d kept := by
  dsimp only
  rw [retainedDifferences_eq_cusp coverage present order hk hp hs kept mem spans]
  refine ⟨?_, (cusp_sturm_le_finalOrdinaryColumns coverage present order hk hp hs).trans spans⟩
  rw [← LinearMap.range_comp]
  exact LinearMap.finrank_range_of_inj (sturmPrefixMap_injective.comp
    (cuspToModFormCharSpace_injective _ _))

end WeightTwoCusps.Eisenstein.CuspBasis.Search
