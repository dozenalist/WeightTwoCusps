module

public import Eisenstein.CuspBasis.Search.ToricCoverage
public import Eisenstein.CuspBasis.Search.SturmSpan
import Eisenstein.CuspBasis.Search.ProductSemantics
import all Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.ToricCatalogue

/-! # Cuspidal Sturm prefixes in the final ordinary candidate array -/

public noncomputable section
open CongruenceSubgroup UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The columns passed to the final exhaustive call in `searchCatalogueStage`. -/
def finalOrdinaryColumns (N k m p : ℕ) (cat : PrimitiveCatalogue) (target : Character) :
    Array ProductColumn :=
  (exhaustivePairs N k m p cat target ++ singleCandidates N k m p cat target).map Subtype.val

private theorem finalOrdinaryColumns_metadata {N k m p : ℕ} {cat : PrimitiveCatalogue}
    {target : Character} (order : target.order ∣ m) :
    Metadata N k m p cat.tables target (finalOrdinaryColumns N k m p cat target) := by
  have admissible (c : ProductColumn) (hc : c ∈ finalOrdinaryColumns N k m p cat target) :
      Admissible N k m p cat.tables target c := by
    obtain ⟨t, _, rfl⟩ := Array.mem_map.mp hc
    exact t.property
  exact ⟨order, fun c hc => (admissible c hc).1, fun c hc => (admissible c hc).2⟩

/-- At the inclusive character Sturm bound, every cuspidal prefix lies in the complex
span of the Fourier columns supplied to the exhaustive ordinary search. -/
theorem cusp_sturm_le_finalOrdinaryColumns_of_newforms {N k m : ℕ} [NeZero N] [NeZero m]
    {p : ℕ+} {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (newforms : NewformToricSpanning N k) (coverage : CoversPrimitiveLabels N m cat)
    (present : target.Presents χ) (order : target.order ∣ m) (hk : 3 ≤ k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) :
    let cols := finalOrdinaryColumns N k m p cat target
    let d := k * (Gamma0 N).index / 12
    (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map (sturmPrefixMap k χ) ≤
      Submodule.span ℂ (Set.range fun i : Fin cols.size => fun n : Fin (d + 1) =>
        cyclotomicValue m (columnReference (.ofOrder m cat.tables) cols[i] d 1)[n.val]!) := by
  let cols := finalOrdinaryColumns N k m p cat target
  let b : BasisData := ⟨N, k, target.label.2, k * (Gamma0 N).index / 12, m, cols, #[], #[]⟩
  let _ : NeZero b.fieldOrder := (inferInstance : NeZero m)
  let model := modelsOfMetadata (b := b) (k := k) present (by omega) rfl hp hs
    (finalOrdinaryColumns_metadata order)
  apply model.ordinary_span_sturm_iff.mpr
  let eval : modFormCharSpace (k : ℤ) χ.toUnitHom →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun f => f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective eval := fun _ _ e => Subtype.ext (DFunLike.ext' e)
  rw [← Submodule.map_le_map_iff_of_injective inj (LinearMap.range _) (Submodule.span ℂ _),
    Submodule.map_span, ← Set.range_comp]
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  refine Submodule.span_mono ?_ (mem_finalOrdinarySpan_of_newforms (p := p)
    newforms coverage present order hk f)
  rintro _ ⟨c, hc, rfl⟩
  have hmem : c ∈ cols := by
    simpa [cols, finalOrdinaryColumns, Array.map_append, or_comm] using hc
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
  exact ⟨⟨i, hi⟩, model.form _ (Array.getElem_mem hi)⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
