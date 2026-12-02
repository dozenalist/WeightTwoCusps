module

public import Eisenstein.CuspBasis.CuspConstants

/-! The difference of the squares of the normalized weight-four level-one
series at z and 2z has constant zero at infinity and nonzero constant at zero. -/

@[expose] public noncomputable section

open UpperHalfPlane WeightTwoCusps WeightTwoCusps.Eisenstein
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.Eisenstein.InfinityCancellation

abbrev square (t : ℕ+) :=
  let F := productFactor 4 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t
  productColumn 8 1 F F

abbrev difference := productCombination [(1, square 1), (-1, square 2)]

private def factorConstant (t : ℕ+) (d : ℕ) : ℚ := ((d.gcd t : ℚ) / (t : ℕ)) ^ 4 * (1 / 240)

private theorem squareBoundary (t : ℕ+) (ht : (t : ℕ) ∣ 2) :
    PrincipalBoundary 2 8 (square t) (fun d ↦ factorConstant t d * factorConstant t d) := by
  have h := principalBoundaryHigh (N := 2) 4 t (by decide) (by decide) ht
  have he : -(Tactic.bernoulliTable 5)[4]! / (2 * (4 : ℚ)) = 1 / 240 := by decide +kernel
  change PrincipalBoundary 2 4 _ (fun d ↦ ((d.gcd t : ℚ) / (t : ℕ)) ^ 4 *
    (-(Tactic.bernoulliTable 5)[4]! / (2 * (4 : ℚ)))) at h
  rw [he] at h
  exact principalBoundaryProduct (k := 4) (l := 4) rfl h h

private def differenceConstant (d : ℕ) :=
  factorConstant 1 d * factorConstant 1 d - factorConstant 2 d * factorConstant 2 d

private theorem differenceBoundary : PrincipalBoundary 2 8 difference differenceConstant := by
  unfold differenceConstant
  simpa only [add_zero, one_mul, neg_one_mul, sub_eq_add_neg]
    using principalBoundaryCons (a := 1) (by norm_num : (1 : ℂ) = ((1 : ℚ) : ℂ))
      (squareBoundary 1 (by decide))
      (principalBoundaryCons (a := -1) (by norm_num : (-1 : ℂ) = ((-1 : ℚ) : ℂ))
        (squareBoundary 2 (by decide)) (principalBoundaryNil 2 8))

-- Both rows are evaluated on the same bundled modular realization.
theorem difference_constants : ∃ F : ModularForm (CongruenceSubgroup.Gamma1 2) 8, ⇑F = difference ∧
    ModularForm.constantTermAt 1 F = 0 ∧
    ModularForm.constantTermAt ModularGroup.S F = (17 / 983040 : ℂ) := by
  obtain ⟨F, hF, _, hb⟩ := differenceBoundary
  refine ⟨F, hF, ?_, ?_⟩
  · rw [hb]
    change ((differenceConstant 2 : ℚ) : ℂ) = 0
    exact_mod_cast (by decide +kernel : differenceConstant 2 = 0)
  · rw [hb]
    change ((differenceConstant 1 : ℚ) : ℂ) = _
    rw [show differenceConstant 1 = 17 / 983040 by decide +kernel]
    norm_num

theorem difference_not_cuspidal : ¬ ∃ f : cuspFormsWithCharacter 8 (1 : DirichletCharacter ℂ 2),
    (f.val : ℍ → ℂ) = difference := by
  rintro ⟨f, hf⟩
  obtain ⟨F, hF, _, hb⟩ := differenceBoundary
  have he : (f.val : ModularForm (CongruenceSubgroup.Gamma1 2) 8) = F :=
    DFunLike.ext' (hf.trans hF.symm)
  have hz := (TauCeti.mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero
    (cuspToModFormCharSpace _ _ f)).mp ⟨f, rfl⟩ ModularGroup.S
  rw [coe_cuspToModFormCharSpace, he, hb] at hz
  exact (by decide +kernel : differenceConstant 1 ≠ 0) (Rat.cast_eq_zero.mp hz)

end WeightTwoCusps.Eisenstein.InfinityCancellation
