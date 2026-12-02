module

public import Dimension.Character.CharacterProducts
public import Dimension.Character.CharacterSturm
public import Dimension.Character.Input
public import Dimension.Character.WeightTwoFormula
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Independence
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Cohen–Oesterlé formula for the odd character modulo four

The two singular cusps give two boundary values in weight three. Multiplying
by the independent corrected Eisenstein series of divisor levels two and four
increases dimension at each weight step. The resulting lower bound attains Sturm's bound.
-/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

abbrev chiFour := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
private abbrev kernelFour := CharacterKernel.ofIntValued ZMod.χ₄

private theorem chiFour_neg : chiFour (-1) = -1 := by
  have h : ZMod.χ₄ (-1) = -1 := by decide
  norm_num [chiFour, MulChar.ringHomComp_apply, h]

private theorem two_le_weightTwo_levelFour :
    2 ≤ Module.finrank ℂ (modFormCharSpace 2 (1 : (ZMod 4)ˣ →* ℂˣ)) := by
  rw [(TauCeti.modFormCharSpaceOneEquiv 4 2).finrank_eq]
  let d : Fin 2 → {d : ℕ // 1 < d ∧ d ∣ 4} := ![⟨2, by decide⟩, ⟨4, by decide⟩]
  have hd : Function.Injective d := by decide
  simpa using ((TauCeti.EisensteinSeries.linearIndependent_correctedE2AtLevel 4).comp d hd
    ).fintype_card_le_finrank

private theorem lowerFour (n : ℕ) :
    n + 2 ≤ Module.finrank ℂ (modFormCharSpace ((2*n+3 : ℕ) : ℤ) chiFour.toUnitHom) := by
  induction n with
  | zero =>
    have h := finrank_modFormCharSpace_eq_cusp_add kernelFour (by decide : (3 : ℤ) ≤ 3)
      (chiFour_neg.trans (by norm_num) : chiFour (-1) = (-1 : ℂ) ^ (3 : ℤ))
    change Module.finrank ℂ (modFormCharSpace 3 chiFour.toUnitHom) =
      Module.finrank ℂ (cuspFormsWithCharacter 3 chiFour) + 2 at h
    change 2 ≤ Module.finrank ℂ (modFormCharSpace 3 chiFour.toUnitHom)
    omega
  | succ n ih =>
    have h := finrank_modFormCharSpace_lt_add (k := (↑(2*n+3 : ℕ) : ℤ))
      (α := chiFour.toUnitHom) two_le_weightTwo_levelFour (by omega)
    have e : chiFour.toUnitHom * (1 : (ZMod 4)ˣ →* ℂˣ) = chiFour.toUnitHom := by
      ext u
      simp
    rw [e] at h
    rw [show (↑(2*n.succ+3 : ℕ) : ℤ) = ↑(2*n+3 : ℕ) + 2 by omega]
    omega

/-- At level four the odd character has cusp dimension `n` in weight `2n+3`. -/
theorem finrank_chiFour_odd (n : ℕ) :
    Module.finrank ℂ (cuspFormsWithCharacter ((2*n+3 : ℕ) : ℤ) chiFour) = n := by
  have lo := lowerFour n
  have hi := finrank_modFormCharSpace_le_sturm (2*n+3) chiFour
  have idx : ((Gamma0 4).index : ℚ) = indexTerm 4 := CongruenceIndex.Gamma0_index' 4
  rw [show indexTerm 4 = 6 by decide +kernel] at idx
  rw [show (Gamma0 4).index = 6 by exact_mod_cast idx] at hi
  have hp : chiFour (-1) = (-1 : ℂ) ^ ((2*n+3 : ℕ) : ℤ) := by
    rw [chiFour_neg, zpow_natCast]
    exact (Odd.neg_one_pow (show Odd (2*n+3) from ⟨n+1, by omega⟩)).symm
  have h := finrank_modFormCharSpace_eq_cusp_add (k := ((2*n+3 : ℕ) : ℤ)) kernelFour
    (by omega) hp
  rw [show cuspTerm kernelFour.contains = 2 by decide +kernel] at h
  change Module.finrank ℂ (modFormCharSpace ((2*n+3 : ℕ) : ℤ) chiFour.toUnitHom) =
    Module.finrank ℂ (cuspFormsWithCharacter ((2*n+3 : ℕ) : ℤ) chiFour) + 2 at h
  omega

/-- The exact formula for every odd Dirichlet character modulo four at every weight. -/
theorem finrank_eq_formula_levelFour_of_odd {χ : DirichletCharacter ℂ 4}
    (K : CharacterKernel χ) (hχ : χ (-1) = -1) (k : ℕ) (hk : 2 ≤ k) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  have he : χ = chiFour := by
    ext u
    have hu : ∀ v : (ZMod 4)ˣ, v = 1 ∨ v = -1 := by decide
    rcases hu u with rfl | rfl
    · simp
    · simpa using hχ.trans chiFour_neg.symm
  subst χ
  rw [formula_independent_of_kernel k K kernelFour]
  apply (finrank_eq_formula_iff_weights_three_to_sixteen kernelFour).mpr _ k hk
  intro i hl hu hp
  have ho : Odd i := by
    rcases Nat.even_or_odd i with h | h
    · rw [chiFour_neg, h.neg_one_pow] at hp
      norm_num at hp
    · exact h
  have he : 2 * ((i-3)/2) + 3 = i := by obtain ⟨a, ha⟩ := ho; omega
  have h := finrank_chiFour_odd ((i-3)/2)
  rw [he] at h
  rw [h]
  interval_cases i <;> first | decide +kernel | norm_num at ho

/-- All nonprincipal characters modulo four are odd. -/
theorem finrank_eq_formula_levelFour_nonprincipal {χ : DirichletCharacter ℂ 4}
    (K : CharacterKernel χ) (hn : χ ≠ 1) (k : ℕ) (hk : 2 ≤ k) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  apply finrank_eq_formula_levelFour_of_odd K _ k hk
  have hsq : χ (-1) ^ 2 = 1 := by rw [← map_pow]; simp
  refine (sq_eq_one_iff.mp hsq).resolve_left fun h ↦ hn ?_
  ext u
  have hu : ∀ v : (ZMod 4)ˣ, v = 1 ∨ v = -1 := by decide
  rcases hu u with rfl | rfl
  · simp
  · exact h.trans (MulChar.one_apply_coe (-1 : (ZMod 4)ˣ)).symm

end WeightTwoCusps.CharacterDimension

