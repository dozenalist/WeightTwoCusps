module

public import Dimension.Character.Formula
public import Dimension.Character.Space
public import Dimension.Gamma_0.FullFormula
import Mathlib.Tactic

/-! # Unconditional analytic specializations of the executable formula -/

@[expose] public section
open scoped MatrixGroups
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

theorem formula_independent_of_kernel {χ : DirichletCharacter ℂ N} (k : ℕ)
    (K L : CharacterKernel χ) : formula k K.contains = formula k L.contains := by
  by_cases h : χ (-1) = (-1 : ℂ) ^ k
  · exact_mod_cast (formula_eq_cohenOesterle K h).trans (formula_eq_cohenOesterle L h).symm
  · simp [formula, (parityTest_iff K k).not.mpr h, (parityTest_iff L k).not.mpr h]

theorem finrank_eq_cuspDim_of_parity {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (k : ℕ) (hk : 2 ≤ k) (h : χ (-1) ≠ (-1 : ℂ) ^ k) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = cuspDim k hk K := by
  rw [finrank_cuspFormsWithCharacter_of_parity (by simpa using h)]
  simp [cuspDim, formula, (parityTest_iff K k).not.mpr h]

/-- Transfer an exact analytic formula to the executable natural-number interface. -/
theorem finrank_eq_cuspDim_of_cohenOesterle {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (k : ℕ) (hk : 2 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k)
    (hd : (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℂ) = cohenOesterle k χ) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = cuspDim k hk K := by
  have hq : (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
    exact_mod_cast hd.trans (formula_eq_cohenOesterle K hp).symm
  rw [cuspDim, ← hq, Nat.floor_natCast]

private theorem card_roots_eq {p : ZMod N → Prop} [DecidablePred p] {q : ℕ → Prop}
    [DecidablePred q] (h : ∀ a : ℕ, p a ↔ q a) :
    (Finset.univ.filter p).card = ((Finset.range N).filter q).card := by
  symm
  apply Finset.card_bij (fun (a : ℕ) _ ↦ (a : ZMod N))
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h a).mpr (Finset.mem_filter.mp ha).2⟩
  · intro a ha b hb hab
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)] using congrArg ZMod.val hab
  · intro x hx
    refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), (h _).mp ?_⟩,
      ZMod.natCast_zmod_val _⟩
    simpa only [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hx).2

theorem ellipticTwo_trivial (N : ℕ) [NeZero N] :
    ellipticTwo (CharacterKernel.trivial N).contains = gamma0EllipticTwoCount N := by
    simp only [ellipticTwo, CharacterKernel.trivial, ite_true, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    congr 1
    apply card_roots_eq
    intro a
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]

theorem ellipticThree_trivial (N : ℕ) [NeZero N] :
    ellipticThree (CharacterKernel.trivial N).contains = gamma0EllipticThreeCount N := by
    simp only [ellipticThree, CharacterKernel.trivial, ite_true, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    congr 1
    apply card_roots_eq
    intro a
    rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]

theorem cuspTerm_trivial (N : ℕ) [NeZero N] :
    cuspTerm (CharacterKernel.trivial N).contains = gamma0CuspCount N := by
  simp [cuspTerm, CharacterKernel.trivial, trivialOnReductionKernel, gamma0CuspCount]

theorem formula_weightTwo_trivial (N : ℕ) [NeZero N] :
    formula 2 (CharacterKernel.trivial N).contains = gamma0Dimension N := by
  rw [formula, ellipticTwo_trivial, ellipticThree_trivial, cuspTerm_trivial, gamma0Dimension]
  norm_num [CharacterKernel.trivial, trivialOnReductionKernel, gammaFour, gammaThree,
    CongruenceIndex.psi, indexTerm]
  ring

theorem finrank_eq_cuspDim_weightTwo_trivial (K : CharacterKernel (1 : DirichletCharacter ℂ N)) :
    Module.finrank ℂ (cuspFormsWithCharacter 2 (1 : DirichletCharacter ℂ N)) =
      cuspDim 2 (by decide) K := by
  rw [(cuspFormsTrivialEquiv N 2).finrank_eq, cuspDim,
    formula_independent_of_kernel 2 K (CharacterKernel.trivial N), formula_weightTwo_trivial,
    ← gamma0CuspForms_dimension_formula, Nat.floor_natCast]

/-- Level one in the usual twelve residue classes. Natural subtraction
accounts for the weight-two exception in the class `2 mod 12`. -/
def levelOneCuspDim (k : ℕ) : ℕ :=
  if Even k then if k % 12 = 2 then k / 12 - 1 else k / 12 else 0

theorem finrank_levelOne (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℂ (CuspForm 𝒮ℒ k) = levelOneCuspDim k := by
  by_cases he : Even k
  · rw [levelOneCuspDim, ite_eq_left he]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have h := CuspForm.rank_eq_zero_of_weight_lt_twelve (by decide : (2 : ℤ) < 12)
      rw [← Module.finrank_eq_rank] at h
      exact_mod_cast h
    · have h := ModularForm.rank_eq_one_add_rank_cuspForm (by omega) he
      rw [ModularForm.dimension_level_one k he, ← Module.finrank_eq_rank] at h
      split_ifs with hr
      · rw [ite_eq_left (show k ≡ 2 [MOD 12] from hr)] at h
        have hn : k / 12 = 1 + Module.finrank ℂ (CuspForm 𝒮ℒ k) := by exact_mod_cast h
        omega
      · rw [ite_eq_right (show ¬ k ≡ 2 [MOD 12] from hr)] at h
        have hn : k / 12 + 1 = 1 + Module.finrank ℂ (CuspForm 𝒮ℒ k) := by exact_mod_cast h
        omega
  · rw [levelOneCuspDim, ite_eq_right he, Module.finrank]
    have ho : Odd (k : ℤ) := by exact_mod_cast Nat.not_even_iff_odd.mp he
    have hz := ModularForm.levelOne_odd_weight_rank_zero ho
    have h : Module.rank ℂ (CuspForm 𝒮ℒ k) = 0 := by
      apply rank_zero_iff_forall_zero.mpr
      intro f
      exact CuspForm.ext fun z ↦ congrArg (fun g : ModularForm 𝒮ℒ k ↦ g z)
        ((rank_zero_iff_forall_zero.mp hz) (CuspForm.toModularFormₗ f))
    simp [h]

/-- The general arithmetic expression specializes to the twelve-residue formula. -/
theorem formula_levelOne (k : ℕ) (hk : 2 ≤ k) :
    formula k (CharacterKernel.trivial 1).contains = (levelOneCuspDim k : ℚ) := by
  have hi : indexTerm 1 = 1 := by simp [indexTerm]
  have h₂ : ellipticTwo (CharacterKernel.trivial 1).contains = 1 := by
    have hr (a : ZMod 1) : a ^ 2 + 1 = 0 := Subsingleton.elim _ _
    simp [ellipticTwo, CharacterKernel.trivial, hr]
  have h₃ : ellipticThree (CharacterKernel.trivial 1).contains = 1 := by
    have hr (a : ZMod 1) : a ^ 2 + a + 1 = 0 := Subsingleton.elim _ _
    simp [ellipticThree, CharacterKernel.trivial, hr]
  have hc : cuspTerm (CharacterKernel.trivial 1).contains = 1 := by
    simp [cuspTerm, CharacterKernel.trivial, trivialOnReductionKernel]
  rw [formula, levelOneCuspDim, hi, h₂, h₃, hc]
  by_cases htwo : k = 2
  · subst k
    norm_num [CharacterKernel.trivial, trivialOnReductionKernel, gammaFour, gammaThree]
  by_cases he : Even k
  · simp only [CharacterKernel.trivial, he, decide_true, ite_true, htwo, false_and, ite_false,
      zero_add, mul_one, Nat.cast_one]
    have he' := Nat.even_iff.mp he
    have hq : (k : ℚ) = 12 * ((k / 12 : ℕ) : ℚ) + ((k % 12 : ℕ) : ℚ) := by
      exact_mod_cast (show k = 12 * (k / 12) + k % 12 by omega)
    have hr : k % 12 < 12 := Nat.mod_lt _ (by decide)
    unfold gammaFour gammaThree
    rw [← Nat.mod_mod_of_dvd k (by decide : 4 ∣ 12), ← Nat.mod_mod_of_dvd k (by decide : 3 ∣ 12)]
    generalize hrem : k % 12 = r at hr hq ⊢
    interval_cases r <;> first | omega |
      (norm_num at hq ⊢
       try rw [Nat.cast_sub (by omega : 1 ≤ k / 12), Nat.cast_one]
       linarith)
  · simp [CharacterKernel.trivial, he]

theorem finrank_eq_cuspDim_levelOne {χ : DirichletCharacter ℂ 1} (K : CharacterKernel χ)
    (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = cuspDim k hk K := by
  obtain rfl := DirichletCharacter.level_one χ
  have hΓ : Gamma0 1 = Gamma 1 := by
    rw [Gamma_one_top, Subgroup.eq_top_iff']
    exact fun g ↦ Gamma0_mem.mpr (Subsingleton.elim _ _)
  have transport {A B : Subgroup (GL (Fin 2) ℝ)} [A.HasDetOne] [B.HasDetOne] (h : A = B) :
      Module.finrank ℂ (CuspForm A k) = Module.finrank ℂ (CuspForm B k) := by subst B; rfl
  rw [(cuspFormsTrivialEquiv 1 k).finrank_eq, hΓ, transport Gamma_one_coe_eq_SL, finrank_levelOne k hk,
    cuspDim, formula_independent_of_kernel k K (CharacterKernel.trivial 1),
    formula_levelOne k hk, Nat.floor_natCast]

end WeightTwoCusps.CharacterDimension
