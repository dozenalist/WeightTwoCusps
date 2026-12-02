module

public import Dimension.Character.EisensteinBoundary
import Mathlib.Tactic

/-! # The boundary contribution for every character

The Eisenstein boundary counts the translation cycles on which the cusp
inertia lies in the character kernel. The central element −1 selects the
characters compatible with the weight.
-/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

open Classical in
/-- The signed expression for the boundary contribution, suitable for summing
over a family of characters. -/
def characterBoundaryCount (k : ℕ) (α : (ZMod N)ˣ →* ℂˣ) : ℤ :=
  if Even k then
    (if -1 ∈ α.ker then (singularCycleCount T α.ker : ℤ) else 0)
  else (singularCycleCount T α.ker : ℤ) -
    (if -1 ∈ α.ker then (singularCycleCount T α.ker : ℤ) else 0)

omit [NeZero N] in
open Classical in
private theorem characterBoundaryCount_eq_ite (k : ℕ) (χ : DirichletCharacter ℂ N) :
    characterBoundaryCount k χ.toUnitHom =
      if χ (-1) = (-1 : ℂ) ^ k then (singularCycleCount T χ.toUnitHom.ker : ℤ) else 0 := by
  have hc : (-1 : (ZMod N)ˣ) ∈ χ.toUnitHom.ker ↔ χ (-1) = 1 :=
    ⟨fun h ↦ congrArg Units.val (MonoidHom.mem_ker.mp h), fun h ↦ Units.ext h⟩
  by_cases he : Even k
  · simp only [characterBoundaryCount, ite_eq_left he, hc, he.neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp he
    have hs : χ (-1) = 1 ∨ χ (-1) = -1 := sq_eq_one_iff.mp (by
      rw [← map_pow, neg_one_sq, map_one])
    simp only [characterBoundaryCount, ite_eq_right he, hc, ho.neg_one_pow]
    rcases hs with h | h <;> rw [h] <;> norm_num

/-- In every weight at least three, the analytic modular-form dimension is
the cusp-form dimension plus the character's boundary contribution. -/
theorem finrank_modFormCharSpace_eq_cusp_add_boundaryCount (k : ℕ) (hk : 3 ≤ k)
    (α : (ZMod N)ˣ →* ℂˣ) :
    (Module.finrank ℂ (modFormCharSpace (k : ℤ) α) : ℤ) =
      (Module.finrank ℂ (cuspFormCharSpace (k : ℤ) α) : ℤ) + characterBoundaryCount k α := by
  classical
  let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom α
  have hα : χ.toUnitHom = α := by
    simp only [χ, MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply]
  rw [← hα, characterBoundaryCount_eq_ite]
  by_cases hp : χ (-1) = (-1 : ℂ) ^ k
  · let K := CharacterKernel.ofCharacter χ
    rw [ite_eq_left hp, singularCycleCount_T K]
    exact_mod_cast finrank_modFormCharSpace_eq_cusp_add (k := (k : ℤ)) K (by exact_mod_cast hk)
      (by simpa using hp)
  · have hne : (χ.toUnitHom (-1) : ℂ) ≠ (-1 : ℂ) ^ (k : ℤ) := by simpa using hp
    rw [ite_eq_right hp, TauCeti.modFormCharSpace_eq_bot_of_char_neg_one_ne hne,
      TauCeti.cuspFormCharSpace_eq_bot_of_char_neg_one_ne hne]
    simp

end WeightTwoCusps.CharacterDimension
