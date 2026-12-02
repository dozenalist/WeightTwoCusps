module

public import Dimension.Character.FrickeEmbedding
public import Dimension.Character.FrickeGenus

/-! # The Γ₀ fixed field is a one-variable function field over ℂ -/

@[expose] public noncomputable section
open AlgebraicCurve
open CongruenceSubgroup
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open scoped IntermediateField
namespace WeightTwoCusps.CharacterDimension
variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

def gamma0FrickeJ : gamma0FrickeField N E :=
  ⟨jK N E, (IntermediateField.mem_fixedField_iff _ _).mpr
    (by rintro _ ⟨γ,rfl⟩; exact σHom_jK N E γ.val)⟩

theorem gamma0FrickeJ_transcendental : Transcendental ℂ (gamma0FrickeJ N E) :=
  (transcendental_algebraMap_iff (algebraMap (gamma0FrickeField N E) E).injective).mp
    (transcendental_jK N E)

theorem gamma0FrickeJ_finiteDimensional :
    FiniteDimensional ℂ⟮gamma0FrickeJ N E⟯ (gamma0FrickeField N E) := by
  let L := gamma0FrickeField N E
  let B := ℂ⟮gamma0FrickeJ N E⟯
  let J := B.map L.val
  have hJ : J = ℂ⟮jK N E⟯ := by
    simp only [J, B, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  letI : FiniteDimensional J E := by
    rw [hJ, ← fixedField_eq]
    exact finiteDimensional_fixedField N E
  let e : B ≃ₐ[ℂ] J := B.equivMap L.val
  letI : Algebra B E := ((algebraMap L E).comp (algebraMap B L)).toAlgebra
  letI : FiniteDimensional B E := Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl E)
    (RingHom.ext fun x ↦ (congrArg Subtype.val (e.apply_symm_apply x) :
      (e (e.symm x)).val = x.val))
  let i : L →ₗ[B] E := {
    toFun := algebraMap L E
    map_add' := map_add _
    map_smul' := fun c x ↦ map_mul _ (c : L) x }
  exact Module.Finite.of_injective i (algebraMap L E).injective

theorem gamma0FrickeField_finiteDimensional : FiniteDimensional (gamma0FrickeField N E) E := by
  let H := ((σHom N E).comp (Gamma0 N).subtype).range
  have h : H ≤ (σHom N E).range := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨γ.val, rfl⟩
  haveI := finite_range N E
  haveI : Finite H := Finite.of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  change FiniteDimensional (FixedPoints.subfield H E) E
  infer_instance

instance gamma0FrickeField_isCurveOver : IsCurveOver ℂ (gamma0FrickeField N E) := by
  letI := gamma0FrickeJ_finiteDimensional N E
  exact isCurveOver_of_transcendental (gamma0FrickeJ_transcendental N E) inferInstance inferInstance

instance gamma0FrickeField_essFiniteType : Algebra.EssFiniteType ℂ (gamma0FrickeField N E) :=
  essFiniteType_of_transcendental_of_finiteDimensional (gamma0FrickeJ_transcendental N E)
    (gamma0FrickeJ_finiteDimensional N E)

end WeightTwoCusps.CharacterDimension
