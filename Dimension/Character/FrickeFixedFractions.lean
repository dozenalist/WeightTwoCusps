module

public import Dimension.Character.FrickeEmbedding
import Mathlib.Tactic

/-! # Invariant numerators and denominators in the Γ₀ Fricke field

The finite-group denominator argument in the FLT project clears every fixed
field element by a denominator that is itself Γ₀-invariant.
-/

@[expose] public noncomputable section
open CongruenceSubgroup
open scoped P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN.HolDiff
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure

namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]
local notation "R" => ModularCurve.LevelN.ring N

theorem exists_gamma0_fixed_fraction (x : gamma0FrickeField N E) :
    ∃ a b : R, b ≠ 0 ∧ x.val * algebraMap R E b = algebraMap R E a ∧
      ∀ γ : Gamma0 N, ρHom N γ a = a ∧ ρHom N γ b = b := by
  classical
  let H := ((ρHom N).comp (Gamma0 N).subtype).range
  let extend : (R ≃ₐ[ℂ] R) →* (E ≃ₐ[ℂ] E) := IsFractionRing.fieldEquivOfAlgEquivHom ℂ E
  let i (g : H) : (σHom N E).range := ⟨extend g.val, by
    obtain ⟨γ,hγ⟩ := g.property
    exact ⟨γ.val, congrArg extend hγ⟩⟩
  have hi : Function.Injective i := fun _ _ heq ↦ Subtype.ext
    (IsFractionRing.fieldEquivOfAlgEquivHom_injective ℂ R ℂ E (congrArg Subtype.val heq))
  have := finite_range N E
  have : Finite H := Finite.of_injective i hi
  let := Fintype.ofFinite H
  letI : MulSemiringAction H E := MulSemiringAction.compHom E (extend.comp H.subtype)
  obtain ⟨a,b, ha,hb,hb0,he⟩ :=
    P2MW.S_WLight_levelN_structure_package.WLight.exists_fixed_div_of_fixed
      (A := R) (K := E) (G := H) (fun g y ↦ by
        change IsFractionRing.fieldEquivOfAlgEquiv ℂ E E g.val (algebraMap R E y) = _
        rw [IsFractionRing.fieldEquivOfAlgEquiv_algebraMap]
        rfl) x.val (fun g ↦ by
          obtain ⟨γ, hγ⟩ := g.property
          change extend g.val x.val = x.val
          rw [← hγ]
          exact (IntermediateField.mem_fixedField_iff _ _).mp x.property _ ⟨γ, rfl⟩)
  exact ⟨a, b, fun hz ↦ hb0 (hz ▸ map_zero _), he, fun γ ↦
    ⟨ha ⟨ρHom N γ, γ, rfl⟩, hb ⟨ρHom N γ, γ, rfl⟩⟩⟩

end WeightTwoCusps.CharacterDimension
