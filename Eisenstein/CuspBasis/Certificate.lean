module

public import Eisenstein.CuspProduct.Combination
public import Eisenstein.Tactic.ProductModularity
public import Eisenstein.Tactic.ProductCoefficient
public import Eisenstein.Tactic.DimensionBound

/-! # Certificates consumed by the on-demand product basis elaborator -/

@[expose] public noncomputable section

open UpperHalfPlane Module CongruenceSubgroup
namespace WeightTwoCusps.Eisenstein

open scoped MatrixGroups in
/-- Identify the principal character space at level one with full-level cusp forms,
keeping the underlying function definitionally unchanged in the subgroup transport. -/
def cuspFormsFullEquiv (k : ℤ) :
    cuspFormsWithCharacter k (1 : DirichletCharacter ℂ 1) ≃ₗ[ℂ] CuspForm 𝒮ℒ k :=
  let h : Gamma0 1 = Gamma 1 := by
    rw [Gamma_one_top, Subgroup.eq_top_iff']
    exact fun g ↦ Gamma0_mem.mpr (Subsingleton.elim _ _)
  let eqSL : (Gamma0 1 : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ :=
    (congrArg (fun G : Subgroup SL(2, ℤ) ↦ (G : Subgroup (GL (Fin 2) ℝ))) h).trans
      Gamma_one_coe_eq_SL
  (cuspFormsTrivialEquiv 1 k).trans
    { toFun := fun f ↦ f.mcast rfl eqSL.symm
      invFun := fun f ↦ f.mcast rfl eqSL
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Carry the producer's proposed coefficients for a later, independently checked
prefix proof. The predictions have no bearing on the basis proof. -/
def hintedBasis {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (b : Basis (Fin d) ℂ V) (_hints : Fin d → List ℂ) := b

@[simp] theorem hintedBasis_apply {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    (b : Basis (Fin d) ℂ V) (hints : Fin d → List ℂ) (i : Fin d) :
    hintedBasis b hints i = b i := rfl

/-- At full level, modularity and the constant at infinity certify the whole
product combination, including cancellations between its summands. -/
theorem memberAtLevelOne {w : ℕ} {F : ℍ → ℂ} (χ : DirichletCharacter ℂ 1)
    (hm : IsLevelModular 1 w F) (hz : (qExpansion 1 F).coeff 0 = 0) :
    ∃ f : cuspFormsWithCharacter w χ, (f.val : ℍ → ℂ) = F := by
  obtain ⟨g, rfl⟩ := hm
  have hc : ∀ γ, ModularForm.constantTermAt γ g = 0 :=
    fun γ ↦ (constantTermAt_levelOne γ g).trans hz
  let f : CuspForm (Gamma1 1) w :=
    { g.toSlashInvariantForm with
      holo' := g.holo'
      zero_at_cusps' := (ModularForm.isCuspForm_iff g).mp
        ((ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero g).mpr hc) }
  exact ⟨⟨f, (coe_mem_modFormCharSpace_iff _ _ f).mp (levelOne_mem_character g χ)⟩, rfl⟩

/-- The pivot is the first nonzero Fourier degree of each vector. Rows are
basis indices and columns are degrees. Pivots need not be consecutive or monic. -/
def HasIncreasingPivots {d : ℕ} (v : Fin d → ℍ → ℂ) (rows : Fin d → ℕ) : Prop :=
  StrictMono rows ∧ ∀ i, (qExpansion 1 (v i)).coeff (rows i) ≠ 0 ∧
    ∀ n < rows i, (qExpansion 1 (v i)).coeff n = 0

/-- All Fourier coefficients, including those beyond the Sturm bound, lie in ℤ. -/
def HasIntegralExpansion (f : ℍ → ℂ) : Prop :=
  ∀ n, (qExpansion 1 f).coeff n ∈ (Int.castRingHom ℂ).range

/-- Retain the certified normalizations on the proof term for the basis. -/
def checkedProductBasis {N w d : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (v : Fin d → ℍ → ℂ) (rows : Fin d → ℕ) (dual : Matrix (Fin d) (Fin d) ℂ)
    (hmem : ∀ j, ∃ f : cuspFormsWithCharacter w χ, (f.val : ℍ → ℂ) = v j)
    (hdual : ∀ i j, ∑ t, dual i t * (qExpansion 1 (v j)).coeff (rows t) =
      (1 : Matrix (Fin d) (Fin d) ℂ) i j)
    (hdim : finrank ℂ (cuspFormsWithCharacter w χ) ≤ d)
    (tri integral : Bool)
    (_ht : if tri then HasIncreasingPivots v rows else True)
    (_hi : if integral then ∀ i, HasIntegralExpansion (v i) else True) :
    Basis (Fin d) ℂ (cuspFormsWithCharacter w χ) :=
  productBasisOfDualBound v rows dual hmem hdual hdim

@[simp] theorem checkedProductBasis_apply {N w d : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (v : Fin d → ℍ → ℂ) (rows dual hm hd hb tri integral ht hi)
    (j : Fin d) :
    ((checkedProductBasis (w := w) χ v rows dual hm hd hb tri integral ht hi j).val : ℍ → ℂ) =
      v j := productBasisOfDualBound_apply v rows dual hm hd hb j

end WeightTwoCusps.Eisenstein
