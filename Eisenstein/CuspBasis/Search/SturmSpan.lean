module

public import Eisenstein.CuspBasis.Search.SplitCusp
public import Eisenstein.CuspBasis.Search.Soundness
import all Eisenstein.CuspBasis.Search.Soundness

/-! Spanning conditions on the actual Fourier columns at the search precision. -/

public noncomputable section
open CongruenceSubgroup UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- The constant coefficient through the inclusive character Sturm bound. -/
def sturmPrefixMap (k : ℕ) (χ : DirichletCharacter ℂ N) :
    modFormCharSpace (k : ℤ) χ.toUnitHom →ₗ[ℂ] (Fin (k * (Gamma0 N).index / 12 + 1) → ℂ) :=
  prefixMap χ _

theorem sturmPrefixMap_injective : Function.Injective (sturmPrefixMap k χ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply CharacterDimension.eq_zero_of_character_sturm f
  intro n hn
  simpa only [sturmPrefixMap, prefixMap_apply, Pi.zero_apply] using
    congrFun hf ⟨n, Nat.lt_succ_of_le hn⟩

/-- Containment of cuspidal prefixes in the ordinary columns is exactly containment
of the cusp space in the analytic product span. The columns are those of the selector,
interpreted at its chosen positive root. This statement precedes row reduction. -/
theorem ModelsColumns.ordinary_span_sturm_iff {b : BasisData} [NeZero b.fieldOrder]
    {chars tables p hp} (model : ModelsColumns (k := k) χ b chars tables p hp) :
    (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map (sturmPrefixMap k χ) ≤
      Submodule.span ℂ (Set.range fun i : Fin b.products.size =>
        fun n : Fin (k * (Gamma0 N).index / 12 + 1) => cyclotomicValue b.fieldOrder
          (columnReference (.ofOrder b.fieldOrder tables) b.products[i]
            (k * (Gamma0 N).index / 12) 1)[n.val]!) ↔
    LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom) ≤
      Submodule.span ℂ (Set.range fun i : Fin b.products.size => model.F b.products[i]) := by
  rw [← Submodule.map_le_map_iff_of_injective (sturmPrefixMap_injective (k := k) (χ := χ))
    (LinearMap.range _) (Submodule.span ℂ _), Submodule.map_span, ← Set.range_comp]
  have eq (i : Fin b.products.size) : (sturmPrefixMap k χ) (model.F b.products[i]) =
      fun n : Fin (k * (Gamma0 N).index / 12 + 1) => cyclotomicValue b.fieldOrder
        (columnReference (.ofOrder b.fieldOrder tables) b.products[i]
          (k * (Gamma0 N).index / 12) 1)[n.val]! := by
    funext n
    rw [sturmPrefixMap, prefixMap_apply]
    exact (model.ordinary _ (Array.getElem_mem i.isLt) _ n).symm
  simp only [Function.comp_def, eq]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
