module

public import Eisenstein.LevelEightThree
import Eisenstein.Tactic.DimensionBound

/-! # The weight-one character space at level eight

Multiplication by the sum of the three corrected Eisenstein series embeds this
space into the weight-three cusp space. The latter has dimension at most one.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein.Weight3.Level8.Char3

open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm
open Conrey.Level8.Char3 (character)

private def timesCorrection (f : modFormCharSpace 1 character.toUnitHom) :
    cuspFormsWithCharacter 3 character := (correctionProductMembership f).choose

private theorem timesCorrection_apply (f : modFormCharSpace 1 character.toUnitHom) (z : ℍ) :
    (timesCorrection f).val z = f.val z * corrections z :=
  congrFun (correctionProductMembership f).choose_spec z

private def correctionMap :
    modFormCharSpace 1 character.toUnitHom →ₗ[ℂ] cuspFormsWithCharacter 3 character where
  toFun := timesCorrection
  map_add' f g := by
    apply Subtype.ext
    apply DFunLike.ext
    intro z
    change (timesCorrection (f + g)).val z = (timesCorrection f).val z + (timesCorrection g).val z
    simp only [timesCorrection_apply, Submodule.coe_add, add_apply, add_mul]
  map_smul' c f := by
    apply Subtype.ext
    apply DFunLike.ext
    intro z
    change (timesCorrection (c • f)).val z = c * (timesCorrection f).val z
    rw [timesCorrection_apply, timesCorrection_apply, ← mul_assoc]
    rfl

theorem weightOne_dimensionUpper :
    Module.finrank ℂ (modFormCharSpace 1 character.toUnitHom) ≤ 1 := by
  have hI : Function.Injective correctionMap := by
    apply (injective_iff_map_eq_zero correctionMap).mpr
    intro f hf
    by_contra hne
    obtain ⟨g, hg, _, _⟩ := corrections_boundary
    apply ModularForm.mul_ne_zero ⟨1, TauCeti.one_mem_strictPeriods_Gamma1_map 8, one_pos⟩
      (show f.val ≠ 0 from fun h ↦ hne (Subtype.ext h))
      (show g ≠ 0 from fun h ↦ corrections_ne_zero (hg.symm.trans (congrArg DFunLike.coe h)))
    apply DFunLike.ext
    intro z
    change f.val z * g z = 0
    rw [show g z = corrections z from congrFun hg z, ← timesCorrection_apply]
    exact congrArg (fun F : cuspFormsWithCharacter 3 character ↦ F.val z) hf
  have hdim : Module.finrank ℂ (cuspFormsWithCharacter 3 character) ≤ 1 := by
    eisenstein_dimension_bound
  exact (LinearMap.finrank_le_finrank_of_injective hI).trans hdim

/-- Every weight-one form is a scalar multiple of any nonzero seed. -/
theorem weightOne_proportional (f g : modFormCharSpace 1 character.toUnitHom) (hg : g ≠ 0) :
    ∃ c : ℂ, f = c • g := by
  have hpos : 0 < Module.finrank ℂ (modFormCharSpace 1 character.toUnitHom) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨g, hg⟩
  obtain ⟨c, h⟩ := exists_smul_eq_of_finrank_eq_one
    (le_antisymm weightOne_dimensionUpper hpos) hg f
  exact ⟨c, h.symm⟩

end WeightTwoCusps.Eisenstein.Weight3.Level8.Char3
