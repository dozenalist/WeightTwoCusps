module

public import Dimension.Character.FourierOrders
public import Dimension.Character.CharacterSturm
public import Dimension.Character.WeightTwoFormula
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The all-weight principal-character formula at torsion-free genus-zero levels

Rouse and Webb's prescribed cusp orders yield weight-two eta quotients with
every order from zero to the Sturm bound. Products realize every order through
the bound in even weight, giving matching lower and upper dimensions.
-/

@[expose] public noncomputable section

open CongruenceSubgroup
open scoped MatrixGroups

namespace WeightTwoCusps.CharacterDimension

/-- If the initial orders fill the weight-two Sturm interval, it stays full
in every even weight when the index is a multiple of six. -/
theorem finrank_modForm_even_of_weightTwo_orders {N m : ℕ} [NeZero N]
    (h : HasFourierOrders N 2 m) (hi : (Gamma0 N).index = 6 * m) (l : ℕ) :
    Module.finrank ℂ (modFormCharSpace (2 * (l : ℤ)) (1 : (ZMod N)ˣ →* ℂˣ)) = l * m + 1 := by
  have hχ : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by ext; simp
  have hu := finrank_modFormCharSpace_le_sturm (2 * l) (1 : DirichletCharacter ℂ N)
  rw [hχ, hi, Nat.cast_mul, Nat.cast_ofNat, show 2 * l * (6 * m) = l * m * 12 by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 12)] at hu
  apply le_antisymm hu
  rw [(TauCeti.modFormCharSpaceOneEquiv N _).finrank_eq]
  rw [mul_comm (2 : ℤ) (l : ℤ)]
  exact (h.mul l).le_finrank

private def orderBound : ℕ → ℕ
  | 4 => 1
  | 6 | 8 | 9 => 2
  | 12 | 16 => 4
  | 18 => 6
  | _ => 0

private def levelData (N : ℕ) [NeZero N] : Prop :=
  indexTerm N = 6 * (orderBound N : ℚ) ∧
  cuspTerm (CharacterKernel.trivial N).contains = orderBound N + 2 ∧
  ellipticTwo (CharacterKernel.trivial N).contains = 0 ∧
  ellipticThree (CharacterKernel.trivial N).contains = 0

private theorem levelData_cases {N : ℕ} [NeZero N]
    (hN : N ∈ ([4, 6, 8, 9, 12, 16, 18] : List ℕ)) : levelData N := by
  have h4 : levelData 4 := by unfold levelData; decide +kernel
  have h6 : levelData 6 := by unfold levelData; decide +kernel
  have h8 : levelData 8 := by unfold levelData; decide +kernel
  have h9 : levelData 9 := by unfold levelData; decide +kernel
  have h12 : levelData 12 := by unfold levelData; decide +kernel
  have h16 : levelData 16 := by unfold levelData; decide +kernel
  have h18 : levelData 18 := by unfold levelData; decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Exponents at divisor `d` for order `j` at infinity. The other zeros
are at the cusp zero. The entries solve Ligozat's cusp-order equations. -/
private def exponentAt (N d : ℕ) (j : ℤ) : ℤ :=
  match N, d with
  | 4, 1 => 8 - 8 * j
  | 4, 2 => -4
  | 4, 4 => 8 * j
  | 6, 1 => 12 - 5 * j
  | 6, 2 => -6 + j
  | 6, 3 => -4 - j
  | 6, 6 => 2 + 5 * j
  | 8, 1 => 8 - 4 * j
  | 8, 2 => -4 + 2 * j
  | 8, 4 => -2 * j
  | 8, 8 => 4 * j
  | 9, 1 => 6 - 3 * j
  | 9, 3 => -2
  | 9, 9 => 3 * j
  | 12, 1 => 12 - 3 * j
  | 12, 2 => -6 + 2 * j
  | 12, 3 => -4 + j
  | 12, 4 => -j
  | 12, 6 => 2 - 2 * j
  | 12, 12 => 3 * j
  | 16, 1 => 8 - 2 * j
  | 16, 2 => -4 + j
  | 16, 8 => -j
  | 16, 16 => 2 * j
  | 18, 1 => 12 - 2 * j
  | 18, 2 => -6 + j
  | 18, 3 => -4 + j
  | 18, 6 => 2 - j
  | 18, 9 => -j
  | 18, 18 => 2 * j
  | _, _ => 0

private theorem orders_at_levels {N : ℕ} [NeZero N]
    (hN : N ∈ ([4, 6, 8, 9, 12, 16, 18] : List ℕ)) :
    HasFourierOrders N 2 (orderBound N) := by
  apply hasFourierOrders_of_eta (fun i d ↦ exponentAt N (d.val + 1) i.val)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Cohen–Oesterlé for the principal character in every weight at the seven
torsion-free genus-zero levels. -/
theorem finrank_eq_formula_principal_genusZero {N : ℕ} [NeZero N]
    (hN : N ∈ ([4, 6, 8, 9, 12, 16, 18] : List ℕ)) :
    ∀ k : ℕ, 2 ≤ k →
      (Module.finrank ℂ (cuspFormsWithCharacter k (1 : DirichletCharacter ℂ N)) : ℚ) =
        formula k (CharacterKernel.trivial N).contains := by
  let K := CharacterKernel.trivial N
  let m := orderBound N
  have ha : indexTerm N = 6 * (m : ℚ) ∧ cuspTerm K.contains = m + 2 ∧
      ellipticTwo K.contains = 0 ∧ ellipticThree K.contains = 0 := levelData_cases hN
  obtain ⟨hψ, hc, h₂, h₃⟩ := ha
  have hi : (Gamma0 N).index = 6 * m := by
    have hi : ((Gamma0 N).index : ℚ) = indexTerm N := CongruenceIndex.Gamma0_index' N
    exact_mod_cast hi.trans hψ
  apply (finrank_eq_formula_iff_weights_three_to_sixteen K).mpr
  intro k hk _ hp
  have hpar := (parityTest_iff K k).mpr hp
  have he : Even k := by simpa [K, CharacterKernel.trivial] using hpar.symm
  obtain ⟨l, rfl⟩ := he
  have hχ : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by ext; simp
  have hb := finrank_modFormCharSpace_eq_cusp_add (k := ((l + l : ℕ) : ℤ)) K
    (by exact_mod_cast hk) (by simpa only [zpow_natCast] using hp)
  have hm : Module.finrank ℂ (modFormCharSpace ((l + l : ℕ) : ℤ)
      (1 : DirichletCharacter ℂ N).toUnitHom) = l * m + 1 := by
    rw [hχ, Nat.cast_add, ← two_mul]
    exact finrank_modForm_even_of_weightTwo_orders (orders_at_levels hN) hi l
  rw [hm, hc] at hb
  have hq := congrArg (Nat.cast : ℕ → ℚ) hb
  change (Module.finrank ℂ (cuspFormsWithCharacter (l + l : ℕ)
    (1 : DirichletCharacter ℂ N)) : ℚ) = formula _ K.contains
  rw [formula, ite_eq_left hpar]
  simp only [show l + l ≠ 2 by omega, false_and, ite_false, zero_add, hψ, h₂, h₃, hc,
    mul_zero, add_zero, Nat.cast_add, Nat.cast_ofNat]
  push_cast at hq ⊢
  linear_combination -hq

end WeightTwoCusps.CharacterDimension
