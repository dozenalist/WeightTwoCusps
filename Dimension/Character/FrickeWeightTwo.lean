module

public import Dimension.Character.FrickeDescent
public import Dimension.Character.FrickeTame
public import Dimension.Character.FrickeModel

/-! # Weight-two forms on the Γ₀ fixed field

The holomorphic differential attached to a principal-level form descends to
the fixed field exactly when its analytic realization is Γ₀-invariant.
-/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm IntermediateField
open AlgebraicCurve ModularCurve.LevelN CongruenceSubgroup
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_cuspForm_injective.ModularCurve.LevelN.CuspFormAssembly

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]

local notation "L" => gamma0FrickeField N E

theorem full_surjective : Function.Surjective (Φ N E) := by
  by_cases hN : 2 ≤ N
  · exact (frickeRegularDifferentialsEquiv N E hN).surjective
  · have hpos := NeZero.pos N
    obtain rfl : N = 1 := by omega
    intro f
    exact ⟨0, (map_zero _).trans (gammaCuspForms_one_eq_zero f).symm⟩

theorem coeff_mem_iff (ω : regularDifferentials ℂ E) :
    frickeDjCoeff N E ω ∈ L ↔
      ∀ g ∈ ((Gamma0 N) : Subgroup (GL (Fin 2) ℝ)), ⇑(Φ N E ω) ∣[(2 : ℤ)] g = ⇑(Φ N E ω) := by
  rw [gamma0FrickeField, IntermediateField.mem_fixedField_iff]
  constructor
  · rintro h _ ⟨g, hg, rfl⟩
    have h' := (fricke_slash_eq_iff_djCoeff_fixed N E ω g⁻¹).mpr
      (h _ ⟨⟨g⁻¹, (Gamma0 N).inv_mem hg⟩, rfl⟩)
    change ⇑(Φ N E ω) ∣[(2 : ℤ)] g = _
    simpa only [inv_inv] using h'
  · intro h _ hσ
    obtain ⟨g, rfl⟩ := hσ
    apply (fricke_slash_eq_iff_djCoeff_fixed N E ω g.val).mp
    exact h _ ⟨g.val⁻¹, (Gamma0 N).inv_mem g.property, rfl⟩

attribute [local instance] gamma0FrickeField_finiteDimensional gamma0FrickeJ_finiteDimensional

local notation "fixedJ" => gamma0FrickeJ N E

theorem regular_pullback_iff (ω : Ω[L⁄ℂ]) :
    KaehlerDifferential.map ℂ ℂ L E ω ∈ regularDifferentials ℂ E ↔
      ω ∈ regularDifferentials ℂ L := by
  let _ : FiniteDimensional ℂ⟮jK N E⟯ E := by
    rw [← fixedField_eq]
    exact finiteDimensional_fixedField N E
  exact pullback_mem_regularDifferentials_iff fixedJ (jK N E) ω

def regularPullback : regularDifferentials ℂ L →ₗ[ℂ] regularDifferentials ℂ E :=
  (((KaehlerDifferential.map ℂ ℂ L E).restrictScalars ℂ).comp (regularDifferentials ℂ L).subtype).codRestrict
    (regularDifferentials ℂ E) (fun ω ↦ (regular_pullback_iff N E ω).mpr ω.property)

theorem pullback_coeff (ω : Ω[L⁄ℂ]) :
    ∃ q : L, q • KaehlerDifferential.D ℂ L fixedJ = ω ∧
      frickeDjCoeff N E (KaehlerDifferential.map ℂ ℂ L E ω) = q.val := by
  have h := KaehlerDifferential.span_D_eq_top_of_transcendental ℂ fixedJ (gamma0FrickeJ_transcendental N E)
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp (h.symm ▸ Submodule.mem_top : ω ∈ _)
  refine ⟨q, hq, (exists_unique_djCoeff N E _).unique (frickeDjCoeff_spec N E _) ?_⟩
  rw [← hq, map_smul, KaehlerDifferential.map_D]
  change q.val • KaehlerDifferential.D ℂ E (jK N E) = q • KaehlerDifferential.D ℂ E (fixedJ : E)
  rw [← algebraMap_smul E q]
  rfl

def gamma0DifferentialMap : regularDifferentials ℂ L →ₗ[ℂ] gamma0CuspForms N where
  toFun ω := CuspForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (Φ N E (regularPullback N E ω)) ((coeff_mem_iff N E _).mp (by
      obtain ⟨q, _, hq⟩ := pullback_coeff N E ω
      change frickeDjCoeff N E (KaehlerDifferential.map ℂ ℂ L E ω.val) ∈ L
      rw [hq]
      exact q.property))
  map_add' x y := by
    apply DFunLike.ext'
    simp only [CuspForm.coe_ofSlashInvariant, map_add, FunLike.coe_add]
  map_smul' c ω := by
    apply DFunLike.ext'
    simp only [CuspForm.coe_ofSlashInvariant, map_smul, FunLike.coe_smul, RingHom.id_apply]

theorem gamma0DifferentialMap_coe (ω : regularDifferentials ℂ L) :
    ⇑(gamma0DifferentialMap N E ω) = ⇑(Φ N E (regularPullback N E ω)) :=
  CuspForm.coe_ofSlashInvariant ..

theorem gamma0DifferentialMap_injective :
    Function.Injective (gamma0DifferentialMap N E) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro ω h
  have h' : Φ N E (regularPullback N E ω) = 0 := DFunLike.ext'
    ((gamma0DifferentialMap_coe N E ω).symm.trans (congrArg DFunLike.coe h))
  have hz := Φ_injective N E (h'.trans (map_zero _).symm)
  have hz' : KaehlerDifferential.map ℂ ℂ L E ω.val = 0 := congrArg Subtype.val hz
  obtain ⟨q, hq, hcoeff⟩ := pullback_coeff N E ω
  rw [hz'] at hcoeff
  have h0 := (exists_unique_djCoeff N E 0).unique (frickeDjCoeff_spec N E 0) (zero_smul _ _)
  have hq0 : q = 0 := Subtype.ext (hcoeff.symm.trans h0)
  apply Subtype.ext
  simpa [hq0] using hq.symm

theorem gamma0DifferentialMap_surjective :
    Function.Surjective (gamma0DifferentialMap N E) := by
  intro f
  let F := CuspForm.restrict (Subgroup.map_mono (Gamma_le_Gamma0 N)) f
  obtain ⟨ω, hω⟩ := full_surjective N E F
  have hcoeff : frickeDjCoeff N E ω ∈ L := (coeff_mem_iff N E ω).mpr (by
    rw [hω]
    exact f.slash_action_eq')
  let q : L := ⟨frickeDjCoeff N E ω, hcoeff⟩
  let lift := q • KaehlerDifferential.D ℂ L fixedJ
  have hlift : KaehlerDifferential.map ℂ ℂ L E lift = ω.val := by
    dsimp only [lift]
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul E q]
    change q.val • KaehlerDifferential.D ℂ E (fixedJ : E) = _
    exact frickeDjCoeff_spec N E ω
  have hliftr : lift ∈ regularDifferentials ℂ L := (regular_pullback_iff N E lift).mp (hlift ▸ ω.property)
  refine ⟨⟨lift, hliftr⟩, DFunLike.ext' ?_⟩
  rw [gamma0DifferentialMap_coe]
  rw [show regularPullback N E ⟨lift, hliftr⟩ = ω from Subtype.ext hlift, hω]
  rfl

/-- Analytic evaluation identifies regular differentials of the fixed field
with all weight-two cusp forms on Γ₀(N). -/
def gamma0FrickeRegularDifferentialsEquiv : regularDifferentials ℂ L ≃ₗ[ℂ] gamma0CuspForms N :=
  LinearEquiv.ofBijective (gamma0DifferentialMap N E)
    ⟨gamma0DifferentialMap_injective N E, gamma0DifferentialMap_surjective N E⟩

/-- The algebraic genus of the Γ₀ Fricke field is the usual arithmetic genus of X₀(N). -/
instance gamma0FrickeField_hasCanonicalDivisor : HasCanonicalDivisor (K := ℂ) (F := L) :=
  hasCanonicalDivisor_of_isCurveOver

/-- At every positive level the arithmetic genus is the genus used in Riemann–Roch. -/
theorem gamma0FrickeField_genus :
    (AlgebraicCurve.genus ℂ L : ℚ) = gamma0Dimension N := by
  rw [← (finite_and_finrank_regularDifferentials_eq_genus (K := ℂ) (F := L)).2,
    (gamma0FrickeRegularDifferentialsEquiv N E).finrank_eq, gamma0CuspForms_dimension_formula]

/-- The function-field genus, expressed without a choice of canonical divisor. -/
theorem gamma0FrickeField_genusFF :
    (genusFF ℂ L : ℚ) = gamma0Dimension N := by
  obtain ⟨_, _, _, _, hg⟩ :=
    P2MW.S_ModularCurve_twelve_mul_add_mul_index_le_finrank_cuspForm_Gamma.ModularCurve.GenusBoundAssembly.curve_package
      (gamma0FrickeJ_transcendental N E) (gamma0FrickeJ_finiteDimensional N E)
  rw [hg, (gamma0FrickeRegularDifferentialsEquiv N E).finrank_eq, gamma0CuspForms_dimension_formula]

/-- The differential of the j-invariant may be used to form a canonical divisor on X₀(N). -/
theorem gamma0Fricke_dJ_ne_zero : KaehlerDifferential.D ℂ L fixedJ ≠ 0 :=
  KaehlerDifferential.D_ne_zero_of_transcendental ℂ _ (gamma0FrickeJ_transcendental N E)

end WeightTwoCusps.CharacterDimension

