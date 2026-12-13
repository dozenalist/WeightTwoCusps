module

public import Eisenstein.CuspBasis.Search.ToricCatalogue
public import Eisenstein.CuspBasis.Search.LevelOneSpan
public import Eisenstein.CuspBasis.Search.ToricOldforms
public import Eisenstein.CuspBasis.Search.FieldTiers
public import Eisenstein.CuspBasis.Search.SplitCusp

/-! The remaining spanning hypotheses, specialized to the selector's ordinary catalogues. -/

public noncomputable section
open UpperHalfPlane CongruenceSubgroup HeckeRing.GL2
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The analytic input at the native levels of the normalized newforms.
No assumption on oldforms or on the selector is needed in this proposition. -/
def NewformToricSpanning (N : ℕ) (k : ℤ) : Prop :=
  ∀ (M : ℕ) [NeZero M], M ∣ N → ∀ g : Newform M k,
    ToricExpansion (CuspForm.toModularFormₗ g.toCuspForm)

/-- At full level the catalogue is explicit and has no character-table coverage premise. -/
theorem mem_levelOneOrdinarySpan_of_newforms (k : ℕ) (newforms : NewformToricSpanning 1 k)
    {χ : (ZMod 1)ˣ →* ℂˣ} (f : cuspFormCharSpace (k : ℤ) χ)
    (chars : (l : Label) → DirichletCharacter ℂ l.1) :
    ((cuspToModFormCharSpace k χ f).val : ℍ → ℂ) ∈ levelOneOrdinarySpan chars k :=
  mem_levelOneOrdinarySpan_of_primitive_span chars k χ _
    (cusp_mem_ordinary_span_of_newform_toric newforms f)

/-- For a complete primitive table, a native-newform expansion suffices for every
cusp form to belong to the ordinary functions in the exhaustive candidate arrays. -/
theorem mem_finalOrdinarySpan_of_newforms {N m k p : ℕ} [NeZero N] [NeZero m]
    {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (newforms : NewformToricSpanning N k) (coverage : CoversPrimitiveLabels N m cat)
    (present : target.Presents χ) (order : target.order ∣ m) (hk : 3 ≤ k)
    (f : cuspFormCharSpace (k : ℤ) χ.toUnitHom) :
    ((cuspToModFormCharSpace k χ.toUnitHom f).val : ℍ → ℂ) ∈
      Submodule.span ℂ (finalOrdinaryFunctions N k m p cat target) :=
  mem_finalOrdinarySpan_of_primitive_span coverage present order hk _
    (cusp_mem_ordinary_span_of_newform_toric newforms f)

/-- Modular forms of the target character whose functions lie in the executable ordinary span. -/
def finalOrdinarySpace {N : ℕ} (k m p : ℕ) (cat : PrimitiveCatalogue) (target : Character)
    (χ : DirichletCharacter ℂ N) : Submodule ℂ (modFormCharSpace (k : ℤ) χ.toUnitHom) :=
  let eval : modFormCharSpace (k : ℤ) χ.toUnitHom →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun f => f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (Submodule.span ℂ (finalOrdinaryFunctions N k m p cat target)).comap eval

/-- The split differences of the final ordinary span give exactly the target cusp space. -/
theorem map_finalOrdinarySpace_of_newforms {N m k : ℕ} [NeZero N] [NeZero m] {p : ℕ+}
    {cat : PrimitiveCatalogue} {target : Character} {χ : DirichletCharacter ℂ N}
    (newforms : NewformToricSpanning N k) (coverage : CoversPrimitiveLabels N m cat)
    (present : target.Presents χ) (order : target.order ∣ m) (hk : 3 ≤ k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) :
    (finalOrdinarySpace k m p cat target χ).map (splitHeckeDifference hp) =
      LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom) := by
  apply map_products_of_cusp_le hp hs hk
  rintro _ ⟨f, rfl⟩
  exact mem_finalOrdinarySpan_of_newforms newforms coverage present order hk f

end WeightTwoCusps.Eisenstein.CuspBasis.Search
