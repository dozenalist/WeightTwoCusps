module

public import Dimension.Character.Intermediate
import Mathlib.Tactic

/-! # Recovering each character dimension from one-sided estimates

The sum of the actual dimensions is the dimension at level `Γ₁(N)`. Thus upper
bounds for the separate characters are all attained if their sum is a lower
bound for the dimension of the whole space. Rational bounds retain the exact
divisor expression before rounding.
-/

@[expose] public noncomputable section
open scoped MatrixGroups DirectSum
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

/-- An upper bound on each direct summand is exact if the sum of all the upper
bounds is also a lower bound on the total dimension. -/
theorem finrank_eq_of_internal_bounds {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (V : ι → Submodule ℂ W)
    (hd : DirectSum.IsInternal V) (B : ι → ℚ)
    (hu : ∀ i, (Module.finrank ℂ (V i) : ℚ) ≤ B i)
    (hl : ∑ i, B i ≤ (Module.finrank ℂ W : ℚ)) (i : ι) :
    (Module.finrank ℂ (V i) : ℚ) = B i := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hd
  have hs : (∑ j, Module.finrank ℂ (V j)) = Module.finrank ℂ W :=
    (Module.finrank_directSum ℂ (fun j ↦ ↥(V j))).symm.trans e.finrank_eq
  have hq : (∑ j, (Module.finrank ℂ (V j) : ℚ)) = (Module.finrank ℂ W : ℚ) := by
    exact_mod_cast hs
  by_contra h
  exact (not_lt_of_ge (hl.trans_eq hq.symm)) (Finset.sum_lt_sum (fun j _ ↦ hu j)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hu i) h⟩)

variable {N : ℕ} [NeZero N]

open Classical in
/-- One lower bound for `M_k(Γ₁(N))` certifies all the per-character upper bounds. -/
theorem finrank_modFormCharSpace_eq_of_bounds (k : ℤ) (B : ((ZMod N)ˣ →* ℂˣ) → ℚ)
    (hu : ∀ α, (Module.finrank ℂ (modFormCharSpace k α) : ℚ) ≤ B α)
    (hl : ∑ α, B α ≤ (Module.finrank ℂ (ModularForm (Gamma1 N) k) : ℚ))
    (α : (ZMod N)ˣ →* ℂˣ) : (Module.finrank ℂ (modFormCharSpace k α) : ℚ) = B α :=
  finrank_eq_of_internal_bounds _ (isInternal_modFormCharSpace k) B hu hl α

open Classical in
/-- The same certification using only cusp forms and the full cusp dimension. -/
theorem finrank_cuspFormCharSpace_eq_of_bounds (k : ℤ) (B : ((ZMod N)ˣ →* ℂˣ) → ℚ)
    (hu : ∀ α, (Module.finrank ℂ (cuspFormCharSpace k α) : ℚ) ≤ B α)
    (hl : ∑ α, B α ≤ (Module.finrank ℂ (CuspForm (Gamma1 N) k) : ℚ))
    (α : (ZMod N)ˣ →* ℂˣ) : (Module.finrank ℂ (cuspFormCharSpace k α) : ℚ) = B α :=
  finrank_eq_of_internal_bounds _ (isInternal_cuspFormCharSpace k) B hu hl α

end WeightTwoCusps.CharacterDimension
