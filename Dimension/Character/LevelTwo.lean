module

public import Dimension.Character.CharacterSturm
import Mathlib.Tactic

/-! # The dimension formula at level two

The Sturm bound is attained at level two. The weight-four space has two
independent Eisenstein boundary values, hence contains a nonzero form vanishing
at infinity. Multiplication by that form adds at least one dimension per four
weights, since powers of the corrected weight-two Eisenstein series have nonzero
constant term. This gives the classical level-two dimension in all weights.
-/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane

namespace WeightTwoCusps.CharacterDimension

private abbrev M (k : ℤ) := ModularForm (Gamma0 2) k

private theorem principal_rank (k : ℤ) :
    Module.finrank ℂ (modFormCharSpace k (1 : DirichletCharacter ℂ 2).toUnitHom) =
      Module.finrank ℂ (M k) := by
  have h : (1 : DirichletCharacter ℂ 2).toUnitHom = 1 := by ext u; simp
  rw [h]
  exact (TauCeti.modFormCharSpaceOneEquiv 2 k).finrank_eq

private theorem index_two : (Gamma0 2).index = 3 := by
  have hi : ((Gamma0 2).index : ℚ) = indexTerm 2 := CongruenceIndex.Gamma0_index' 2
  rw [show indexTerm 2 = 3 by decide +kernel] at hi
  exact_mod_cast hi

private abbrev constTerm (k : ℤ) : M k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff 0).comp (TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2) k)

private theorem constTerm_apply {k : ℤ} (f : M k) :
    constTerm k f = (qExpansion 1 f).constantCoeff := by
  rw [constTerm, LinearMap.comp_apply, TauCeti.ModularForm.qExpansionLinearMap_apply,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem exists_nonzero_weight_four :
    ∃ B : M 4, B ≠ 0 ∧ constTerm 4 B = 0 := by
  have hr := finrank_modFormCharSpace_eq_cusp_add (k := 4) (CharacterKernel.trivial 2)
    (by decide) (by rw [MulChar.one_apply isUnit_neg_one]; norm_num)
  rw [principal_rank,
    show cuspTerm (CharacterKernel.trivial 2).contains = 2 by decide +kernel] at hr
  have h := (constTerm 4).finrank_range_add_finrank_ker
  have hle := (constTerm 4).range.finrank_le
  rw [Module.finrank_self] at hle
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (by omega : 0 < Module.finrank ℂ (constTerm 4).ker)
  exact ⟨f.val, fun he ↦ hf (Subtype.ext he), f.property⟩

private theorem exists_nonzero_constant (j : ℕ) :
    ∃ f : M ((j : ℤ) * 2), constTerm _ f ≠ 0 := by
  let A := TauCeti.EisensteinSeries.correctedE2 2
  refine ⟨A.pow j, ?_⟩
  rw [constTerm_apply, ModularForm.qExpansion_pow one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map 2), map_pow]
  apply pow_ne_zero
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  norm_num [A]

private theorem rank_jump (k : ℤ) (B : M 4) (hb : B ≠ 0) (h₀ : constTerm 4 B = 0)
    (g : M (k + 4)) (hg : constTerm _ g ≠ 0) :
    Module.finrank ℂ (M k) < Module.finrank ℂ (M (k + 4)) := by
  let m : M k →ₗ[ℂ] M (k + 4) :=
    { toFun := fun f ↦ f.mul B
      map_add' := fun f f' ↦ ModularForm.ext fun z ↦ add_mul (f z) (f' z) _
      map_smul' := fun a f ↦ ModularForm.ext fun z ↦ mul_assoc a (f z) _ }
  have hm : Function.Injective m := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    exact ModularForm.mul_ne_zero ⟨1, TauCeti.one_mem_strictPeriods_Gamma0_map 2, one_pos⟩ hn hb hf
  have hp : m.range < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro H
    obtain ⟨f, hf⟩ := LinearMap.range_eq_top.mp H g
    apply hg
    rw [← hf]
    rw [constTerm_apply] at h₀
    rw [constTerm_apply, show m f = f.mul B from rfl,
      ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map 2),
      map_mul, h₀, mul_zero]
  simpa only [LinearMap.finrank_range_of_inj hm, finrank_top] using
    Submodule.finrank_lt_finrank_of_lt hp

private theorem rank_even (j : ℕ) :
    Module.finrank ℂ (M ((j : ℤ) * 2)) = j / 2 + 1 := by
  have hu := finrank_modFormCharSpace_le_sturm (j * 2) (1 : DirichletCharacter ℂ 2)
  rw [principal_rank, index_two] at hu
  push_cast at hu
  have hl (i : ℕ) : i / 2 + 1 ≤ Module.finrank ℂ (M ((i : ℤ) * 2)) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hs : i < 2
      · obtain ⟨g, hg⟩ := exists_nonzero_constant i
        rw [Nat.div_eq_of_lt hs, zero_add]
        apply Module.finrank_pos_iff_exists_ne_zero.mpr
        exact ⟨g, fun he ↦ hg (he ▸ map_zero _)⟩
      obtain ⟨a, rfl⟩ : ∃ a, i = a + 2 := ⟨i - 2, by omega⟩
      have h := ih a (by omega)
      obtain ⟨B, hb, h₀⟩ := exists_nonzero_weight_four
      have hw : ((a + 2 : ℕ) : ℤ) * 2 = (a : ℤ) * 2 + 4 := by push_cast; ring
      have hex := exists_nonzero_constant (a + 2)
      rw [hw] at hex ⊢
      obtain ⟨g, hg⟩ := hex
      have := rank_jump ((a : ℤ) * 2) B hb h₀ g hg
      omega
  exact le_antisymm (by omega) (hl j)

/-- Every complex Dirichlet character modulo two satisfies the exact formula
in every integer weight in the domain of the Cohen–Oesterlé formula. -/
theorem finrank_eq_formula_levelTwo {χ : DirichletCharacter ℂ 2} (K : CharacterKernel χ)
    (k : ℕ) (hk : 2 ≤ k) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  have hχ : χ = 1 := by
    ext u
    have hu : ∀ v : (ZMod 2)ˣ, v = 1 := by decide
    simp [hu u]
  subst χ
  rw [formula_independent_of_kernel k K (CharacterKernel.trivial 2)]
  apply (finrank_eq_formula_iff_weights_three_to_sixteen (CharacterKernel.trivial 2)).mpr _ k hk
  intro i hl hu hp
  have he : Even i := by
    have h := (parityTest_iff (CharacterKernel.trivial 2) i).mpr hp
    simpa [CharacterKernel.trivial] using h.symm
  have H := finrank_modFormCharSpace_eq_cusp_add (k := (i : ℤ)) (CharacterKernel.trivial 2)
    (by exact_mod_cast hl) (by simpa using hp)
  rw [principal_rank, show cuspTerm (CharacterKernel.trivial 2).contains = 2 by decide +kernel] at H
  have hi : ((i / 2 : ℕ) : ℤ) * 2 = (i : ℤ) := by
    obtain ⟨a, ha⟩ := he
    omega
  have hr := rank_even (i / 2)
  rw [hi, H] at hr
  have hd : Module.finrank ℂ (cuspFormsWithCharacter (i : ℤ) (1 : DirichletCharacter ℂ 2)) =
      i / 4 - 1 := by omega
  rw [hd]
  interval_cases i <;> first | decide +kernel | norm_num at he

/-- The executable dimension at level two, for every weight at least two. -/
theorem finrank_eq_cuspDim_levelTwo {χ : DirichletCharacter ℂ 2} (K : CharacterKernel χ)
    (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = cuspDim k hk K := by
  rw [cuspDim, ← finrank_eq_formula_levelTwo K k hk, Nat.floor_natCast]

end WeightTwoCusps.CharacterDimension
