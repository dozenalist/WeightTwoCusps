module

public import Dimension.Character.QuerDescent
public import Dimension.Character.OddDescent
public import TauCeti.NumberTheory.ModularForms.Conjugate
import Mathlib.Tactic

/-! # Character conjugacy for rational and quadratic cyclotomic value fields

For character orders `1, 2, 3, 4, 6` the units modulo the order are represented
by `±1`. Two characters with the same kernel are therefore equal or inverse.
Complex conjugation identifies the inverse-character cusp spaces in all weights.
-/

@[expose] public noncomputable section

open scoped MatrixGroups
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ}

/-- Conjugation preserves dimension when the character is inverted. -/
theorem finrank_cuspFormCharSpace_inv (k : ℤ) (α : (ZMod N)ˣ →* ℂˣ) :
    Module.finrank ℂ (cuspFormCharSpace k α⁻¹) = Module.finrank ℂ (cuspFormCharSpace k α) := by
  let e := CuspForm.conjCharSpace k α
  let σ := starRingAut (R := ℂ)
  exact (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ e.toAddEquiv σ.bijective
    (fun z v ↦ e.map_smulₛₗ z v))).symm

private theorem smallOrder_units {n : ℕ} (hn : n ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) :
    ∀ r : Fin n, r.val.Coprime n → r.val = 1 ∨ r.val + 1 = n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem eq_or_inv_of_mutual_powers {G : Type*} [CommGroup G] [Finite G] {α β : G}
    (hab : β ∈ Subgroup.zpowers α) (hba : α ∈ Subgroup.zpowers β)
    (hn : orderOf α ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) : β = α ∨ β = α⁻¹ := by
  classical
  have ho := Nat.dvd_antisymm (orderOf_dvd_of_mem_zpowers hab) (orderOf_dvd_of_mem_zpowers hba)
  obtain ⟨s, hs⟩ := (isOfFinOrder_of_finite α).mem_powers_iff_mem_zpowers.mpr hab
  let r := s % orderOf α
  have hr : r < orderOf α := Nat.mod_lt _ (orderOf_pos α)
  have he : α ^ r = β := (pow_mod_orderOf α s).trans hs
  have hc : r.Coprime (orderOf α) := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    by_contra h
    rw [← he, (isOfFinOrder_of_finite α).orderOf_pow α r] at ho
    have hp := orderOf_pos α
    have := Nat.gcd_pos_of_pos_left r hp
    exact (Nat.div_lt_self hp (by omega : 1 < (orderOf α).gcd r)).ne ho
  rcases smallOrder_units hn ⟨r, hr⟩ hc with h | h
  · left
    rw [← he, show r = 1 from h, pow_one]
  · right
    apply eq_inv_of_mul_eq_one_left
    rw [← he, ← pow_succ, show r + 1 = orderOf α from h, pow_orderOf_eq_one]

theorem eq_or_inv_of_ker_eq_smallOrder {α β : (ZMod N)ˣ →* ℂˣ} (hker : α.ker = β.ker)
    (hn : orderOf α ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) : β = α ∨ β = α⁻¹ :=
  eq_or_inv_of_mutual_powers ((ker_le_ker_iff_mem_zpowers α β).mp hker.le)
    ((ker_le_ker_iff_mem_zpowers β α).mp hker.ge) hn

/-- In all weights, the dimension for these five character orders depends only on
the character kernel. -/
theorem finrank_eq_of_ker_eq_smallOrder (k : ℤ) {α β : (ZMod N)ˣ →* ℂˣ}
    (hker : α.ker = β.ker) (hn : orderOf α ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) :
    Module.finrank ℂ (cuspFormCharSpace k β) = Module.finrank ℂ (cuspFormCharSpace k α) := by
  rcases eq_or_inv_of_ker_eq_smallOrder hker hn with rfl | h
  · rfl
  · rw [h, finrank_cuspFormCharSpace_inv]

/-- For these orders Quer's even-weight descent requires only the ordinary
dimension formula on the intermediate congruence subgroups. -/
theorem finrank_eq_formula_of_even_intermediate_smallOrder {χ : DirichletCharacter ℂ N}
    [NeZero N] (K : CharacterKernel χ) {k : ℕ} (hk : 3 ≤ k) (he : Even k) (hp : χ (-1) = 1)
    (hn : orderOf χ.toUnitHom ∈ ({1, 2, 3, 4, 6} : Finset ℕ))
    (hrr : ∀ H : Subgroup (ZMod N)ˣ, χ.toUnitHom.ker ≤ H →
      12 * (Module.finrank ℂ (CuspForm (gammaH H) k) : ℤ) =
        evenCycleEuler k (gammaH H).index (Nat.card (cycles (gammaH H) S))
          (Nat.card (cycles (gammaH H) (S * T))) (Nat.card (cycles (gammaH H) T))) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains :=
  finrank_eq_formula_of_even_intermediate K hk he hp
    (fun _ hb ↦ finrank_eq_of_ker_eq_smallOrder _ hb.symm hn) hrr

/-- The odd-weight intermediate-group formula also suffices at these character
orders. Complex conjugation supplies the multiplicity equality in the inversion. -/
theorem finrank_eq_formula_of_odd_intermediate_smallOrder {χ : DirichletCharacter ℂ N}
    [NeZero N] (K : CharacterKernel χ) {k : ℕ} (hk : 3 ≤ k) (ho : Odd k) (hp : χ (-1) = -1)
    (hn : orderOf χ.toUnitHom ∈ ({1, 2, 3, 4, 6} : Finset ℕ))
    (hrr : ∀ H : Subgroup (ZMod N)ˣ, χ.toUnitHom.ker ≤ H →
      12 * (Module.finrank ℂ (CuspForm (gammaH H) k) : ℤ) =
        oddIntermediateEuler k H - oddIntermediateEuler k (addMinusOne H)) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains :=
  finrank_eq_formula_of_odd_intermediate K hk ho hp
    (fun _ hb ↦ finrank_eq_of_ker_eq_smallOrder _ hb.symm hn) hrr

end WeightTwoCusps.CharacterDimension
