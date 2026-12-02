module

public import Dimension.Character.Space
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Dimension growth under multiplication of modular forms

If two independent forms of the same weight and character multiply a nonzero
character space, its dimension strictly increases. Equality would make the
quotient of the two forms act as an endomorphism with a complex eigenvalue.
-/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {α β : (ZMod N)ˣ →* ℂˣ}

private def mulCharacter (k : ℤ) (α : (ZMod N)ˣ →* ℂˣ) {j : ℤ}
    (A : modFormCharSpace j β) :
    modFormCharSpace k α →ₗ[ℂ] modFormCharSpace (k + j) (α * β) where
  toFun f := ⟨f.val.mul A.val, by
    apply (mem_modFormCharSpace_iff_nebentypus _ _ _).mpr
    intro g
    change ((⇑f.val * ⇑A.val) ∣[k + j] (mapGL ℝ (g : SL(2, ℤ)))) = _
    rw [ModularForm.mul_slash, (mem_modFormCharSpace_iff_nebentypus _ _ _).mp f.property g,
      (mem_modFormCharSpace_iff_nebentypus _ _ _).mp A.property g]
    funext z
    simp [ModularForm.coe_mul]
    ring⟩
  map_add' f g := Subtype.ext (ModularForm.ext fun z ↦ add_mul (f.val z) (g.val z) _)
  map_smul' a f := Subtype.ext (ModularForm.ext fun z ↦ mul_assoc a (f.val z) _)

private theorem mulCharacter_ne_zero {k j : ℤ} {A : modFormCharSpace j β}
    (hA : A ≠ 0) {f : modFormCharSpace k α} (hf : f ≠ 0) :
    mulCharacter k α A f ≠ 0 := by
  have h := ModularForm.mul_ne_zero
    ⟨(1 : ℝ), TauCeti.one_mem_strictPeriods_Gamma1_map N, one_pos⟩
    (show f.val ≠ 0 from fun e ↦ hf (Subtype.ext e))
    (show A.val ≠ 0 from fun e ↦ hA (Subtype.ext e))
  exact fun hz ↦ h (congrArg Subtype.val hz)

/-- Multiplication by two independent forms in a common diamond eigenspace
increases the dimension of every nonzero eigenspace by at least one. -/
theorem finrank_modFormCharSpace_lt_add {k j : ℤ}
    (hβ : 2 ≤ Module.finrank ℂ (modFormCharSpace j β))
    (hd : 0 < Module.finrank ℂ (modFormCharSpace k α)) :
    Module.finrank ℂ (modFormCharSpace k α) <
      Module.finrank ℂ (modFormCharSpace (k + j) (α * β)) := by
  classical
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hβ
  let A := v 0
  let B := v 1
  have hAB (c : ℂ) : A ≠ c • B := by
    intro heq
    apply hv.notMem_span 0
    rw [show v 0 = c • v 1 from heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by decide, rfl⟩)
  let m := mulCharacter k α B
  have hi : Function.Injective m := (injective_iff_map_eq_zero m).mpr fun f h ↦
    by_contra fun hne ↦ mulCharacter_ne_zero (hv.ne_zero 1) hne h
  by_contra! hle
  have heq := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hle
  have hs : Function.Surjective m := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hi]
    exact heq
  let e := LinearEquiv.ofBijective m ⟨hi, hs⟩
  let L := e.symm.toLinearMap.comp (mulCharacter k α A)
  letI : Nontrivial (modFormCharSpace k α) := Module.nontrivial_of_finrank_pos hd
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue L
  obtain ⟨f, hfc, hf⟩ := hc.exists_hasEigenvector
  have hg : mulCharacter k α A f = c • m f := by
    have hh := Module.End.mem_eigenspace_iff.mp hfc
    change e.symm (mulCharacter k α A f) = c • f at hh
    have eq := congrArg e hh
    rw [e.apply_symm_apply, map_smul] at eq
    exact eq
  apply mulCharacter_ne_zero (sub_ne_zero.mpr (hAB c)) hf
  apply Subtype.ext
  apply ModularForm.ext
  intro z
  have hz := congrArg (fun u : modFormCharSpace (k + j) (α * β) ↦ u.val z) hg
  change f.val z * A.val z = c * (f.val z * B.val z) at hz
  change f.val z * (A.val z - c * B.val z) = 0
  linear_combination hz

end WeightTwoCusps.CharacterDimension

