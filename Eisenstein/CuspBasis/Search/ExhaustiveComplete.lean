module

public import Eisenstein.CuspBasis.Search.ExtendComplete
public import Eisenstein.CuspBasis.Search.MatrixComplete
public import Eisenstein.CuspBasis.Search.StageComplete
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.RetainedSpanning
import all Eisenstein.CuspBasis.Search.ToricSturm
import all Eisenstein.CuspBasis.Search.SturmSpan
import all Eisenstein.CuspBasis.Search.Soundness
import all Eisenstein.CuspBasis.Search.Certificate
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.CuspBasis.Search.EchelonSpan

/-! Success of the exhaustive ordinary stage on covered character catalogues. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search
open Module Submodule CongruenceSubgroup

variable {m : ℕ} [NeZero m]

theorem extend_complete (inv : InvertsPivots m) (ts : Tables) (last : ℕ)
    {P : ProductColumn → Prop} (cs : Array ProductColumn) (valid : ∀ c ∈ cs, P c)
    (cache : FourierCache (.ofOrder m ts))
    {reader : ColumnReader (.ofOrder m ts)} (total : reader.Total) :
    ∃ s : {s : Span (.ofOrder m ts) last P // ∀ c ∈ (#[] : Array ProductColumn), c ∈ s.terms},
      ∃ cache' : FourierCache (.ofOrder m ts), extend (.ofOrder m ts) reader last
        ⟨#[],#[],#[],by simp,by simp⟩ cs valid cache = .ok (s,cache') ∧
      ExtendResult (m := m) s.val cs := by
  classical
  apply extend_complete_of_insert _ _ _ _ _ total
  intro rs c old v
  obtain ⟨out, run, piv, red, space, size⟩ := insertColumn_complete rs old.pivots old.canonical v
    (by simp [v]) (columnReference_reduced m ts c last 1) inv
  exact ⟨out,run,old.afterInsert piv red _ space (fun mem => by simpa [mem] using size)
    (fun miss => by simpa [miss] using size),space,size⟩

private theorem matrixForTargets {ts k p d} {P : ProductColumn → Prop} (inv : InvertsPivots m)
    (s : Span (.ofOrder m ts) d P) (targets : {rs // TargetRows (.ofOrder m ts) k p d s.terms rs})
    (piv : PivotBasis m (d+1) targets.val) :
    let ps := pivotDegrees d targets.val
    let h := d+1+ps.size
    let eqs := s.columns.map (conditionColumn (.ofOrder m) targets.val ps)
    ∃ rows, coordinateRows (.ofOrder m) h eqs = .ok rows ∧ PivotBasis m h rows ∧
      ∀ c ∈ eqs, rowPrefix m h c ∈ pivotSpan m h rows.toList := by
  intro ps h eqs
  apply coordinateRows_complete inv
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := Array.mem_map.mp hc
    rw [s.columns_eq] at hb
    obtain ⟨t,_,rfl⟩ := Array.mem_map.mp hb
    let b := columnReference (.ofOrder m ts) t d 1
    have sz : b.size = d+1 := columnReference_size ..
    have len : (residual (.ofOrder m) targets.val b).size = d+1 := by
      apply Array.foldl_induction (as := targets.val) (f := eliminate (.ofOrder m))
        (fun _ (w : Column) => w.size = d+1) sz
      intro i w hw
      have hi := piv.pivots.height _ (Array.getElem_mem_toList i.isLt)
      simp only [eliminate]; split
      · exact hw
      · simp [hw,Nat.min_eq_left hi]
    change (residual (.ofOrder m) targets.val b ++ ps.map (fun n => b[n]!)).size = _
    simp [len,h]
  · intro c hc
    obtain ⟨b,hb,rfl⟩ := Array.mem_map.mp hc
    rw [s.columns_eq] at hb
    obtain ⟨t,_,rfl⟩ := Array.mem_map.mp hb
    exact conditionColumn_reduced (ValueField.lower_length_pos m) piv.canonical
      (columnReference_reduced m ts t d 1) ps

theorem coordinates_total {ts k p d} {P : ProductColumn → Prop} (inv : InvertsPivots m)
    (s : Span (.ofOrder m ts) d P) (targets : {rs // TargetRows (.ofOrder m ts) k p d s.terms rs})
    (piv : PivotBasis m (d+1) targets.val) : (coordinates? s targets).isOk = true := by
  obtain ⟨rows, run, _⟩ := matrixForTargets inv s targets piv
  unfold coordinates?
  split
  · rfl
  · dsimp only
    split
    · next err hr => cases hr.symm.trans run
    · split <;> rfl

private theorem remaining_ordinary (ts : Tables) (d : ℕ) (cs : Array ProductColumn) :
    remainingSpan (fun c => rowPrefix m (d+1) (columnReference (.ofOrder m ts) c d 1)) cs.toList =
      ordinaryColumnSpan m ts d cs := by
  rw [remainingSpan_eq]
  unfold ordinaryColumnSpan
  congr 1
  ext x
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hc)
    exact ⟨⟨i,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_, Array.getElem_mem_toList i.isLt, rfl⟩

private theorem ordinary_eq_columns {ts : Tables} {P : ProductColumn → Prop} {d : ℕ}
    (s : Span (.ofOrder m ts) d P) :
    ordinaryColumnSpan m ts d s.terms =
      span ℂ {x | ∃ c ∈ s.columns, x = rowPrefix m (d+1) c} := by
  unfold ordinaryColumnSpan
  rw [s.columns_eq]
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,Array.mem_map.mpr ⟨_,Array.getElem_mem i.isLt,rfl⟩,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨t,ht,rfl⟩ := Array.mem_map.mp hc
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ht
    exact ⟨⟨i,hi⟩,rfl⟩

/-- A total reader and any list spanning the cusp space suffice for the ordinary solve. -/
theorem searchStage_isOk_of_span {N k : ℕ} [NeZero N] {p : ℕ+}
    {ts : Tables} {target : Character} {χ : DirichletCharacter ℂ N}
    (inv : InvertsPivots m) (present : target.Presents χ) (hk : 3 ≤ k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    {terms : Array ProductColumn} (meta' : Metadata N k m p ts target terms)
    (spans : (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map
      (sturmPrefixMap k χ) ≤ ordinaryColumnSpan m ts (k * (Gamma0 N).index / 12) terms)
    {reader : ColumnReader (.ofOrder m ts)} (total : reader.Total)
    {P : ProductColumn → Prop} (valid : ∀ c ∈ terms, P c)
    (widen translate : Bool) (tr : ∀ c, P c → P {c with prime := p})
    (cache : FourierCache (.ofOrder m ts)) :
    let d := k * (Gamma0 N).index / 12
    let dim := finrank ℂ (cuspFormCharSpace (k : ℤ) χ.toUnitHom)
    (searchStage (.ofOrder m ts) reader k p d dim terms widen translate
      P valid tr cache).isOk = true := by
  intro d dim
  obtain ⟨s,c1,run,kept⟩ := extend_complete inv ts d terms valid cache total
  obtain ⟨rs,c2,run',basis,sub,stop⟩ :=
    cuspTargets_complete (k := k) (p := p) (dim := dim) total inv s.val c1
  have ord := kept.keptSpan
  rw [remaining_ordinary] at ord
  have cover := kept.complete
  rw [remaining_ordinary] at cover
  have rep := spans.trans (ord.trans cover).symm.le
  have metaKept : Metadata N k m p ts target s.val.terms :=
    ⟨meta'.1, fun c h => meta'.2.1 c (kept.fromCandidates c h),
      fun c h => meta'.2.2 c (kept.fromCandidates c h)⟩
  have eq := differenceColumnSpan_eq_cusp present hk hp hs metaKept rep
  rw [eq] at sub stop
  have rank : finrank ℂ ((LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map
      (sturmPrefixMap k χ)) = dim := by
    rw [← LinearMap.range_comp]
    exact LinearMap.finrank_range_of_inj (sturmPrefixMap_injective.comp
      (cuspToModFormCharSpace_injective _ _))
  have nt : rs.val.size = dim := stop.elim id (fun back => by
    rw [basis.rank, le_antisymm sub back]; exact rank)
  have inc := sub.trans rep
  have count : rs.val.size ≤ s.val.terms.size := by
    rw [basis.rank,kept.count,kept.basis.rank,← ord]
    exact Submodule.finrank_mono inc
  obtain ⟨rows, rowRun, rowBasis, rowCover⟩ := matrixForTargets inv s.val rs basis
  have solved := coordinates_isSome_of_ordinary_span s.val rs basis.pivots basis.distinct count
    (fun j => ordinary_eq_columns s.val ▸
      inc (Submodule.subset_span ⟨_, Array.getElem_mem_toList j.isLt, rfl⟩))
    rows rowBasis.canonical rowRun rowBasis.pivots rowCover
  obtain ⟨xs,cert,success⟩ := searchStage_found_of_coordinates _ k p d dim terms valid widen
    translate tr cache c1 c2 s rs run run' nt solved
  exact (congrArg Except.isOk success).trans rfl

/-- At the final field order, the exhaustive ordinary catalogue always reaches the
mathematical dimension and solves every selected target. This is where the toric
spanning theorem enters the executable success proof. -/
theorem exhaustive_searchStage_isOk {N k : ℕ} [NeZero N]
    {p : ℕ+} {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (inv : InvertsPivots m) (coverage : CoversPrimitiveLabels N m cat)
    (present : target.Presents χ) (order : target.order ∣ m) (hk : 3 ≤ k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    {P : ProductColumn → Prop} (valid : ∀ c ∈ finalOrdinaryColumns N k m p cat target, P c)
    (widen translate : Bool) (tr : ∀ c, P c → P {c with prime := p})
    (cache : FourierCache (.ofOrder m cat.tables)) :
    let d := k * (Gamma0 N).index / 12
    let dim := finrank ℂ (cuspFormCharSpace (k : ℤ) χ.toUnitHom)
    let terms := finalOrdinaryColumns N k m p cat target
    let ctx := FourierContext.ofOrder m cat.tables
    (searchStage ctx (fun c l q => checkedFourierColumn _ c l q) k p d dim terms widen translate
      P valid tr cache).isOk = true := by
  intro d dim terms ctx
  exact searchStage_isOk_of_span inv present hk hp hs (finalOrdinaryColumns_metadata order)
    (cusp_sturm_le_finalOrdinaryColumns coverage present order hk hp hs)
    (checkedFourierColumn_total ctx) valid widen translate tr cache

/-- A tier that permits widening can return a basis or request the next field.
It cannot fail when its field operations are total. -/
theorem widening_searchStage_isOk {ts k p d dim} {P : ProductColumn → Prop} (inv : InvertsPivots m)
    (terms : Array ProductColumn) (valid : ∀ c ∈ terms, P c) (translate : Bool)
    (tr : ∀ c, P c → P {c with prime := p}) (cache : FourierCache (.ofOrder m ts)) :
    let ctx := FourierContext.ofOrder m ts
    (searchStage ctx (fun c l q => checkedFourierColumn _ c l q) k p d dim terms true translate
      P valid tr cache).isOk = true := by
  intro ctx
  have total := checkedFourierColumn_total ctx
  obtain ⟨s,c1,run,_⟩ := extend_complete inv ts d terms valid cache total
  obtain ⟨rs, c2, run', piv, _⟩ :=
    cuspTargets_complete (k := k) (p := p) (dim := dim) total inv s.val c1
  exact searchStage_canWiden_isOk _ _ _ _ _ _ valid translate tr cache c1 c2 s rs run run'
    (coordinates_total inv s.val rs piv)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
