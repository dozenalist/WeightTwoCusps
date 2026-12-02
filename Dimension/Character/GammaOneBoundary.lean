module

public import Dimension.Character.CharacterBoundary
public import Dimension.Character.GammaOneCycles
public import Dimension.Character.DimensionBounds
import Mathlib.Tactic.Linarith

/-! # The full-level lower bound needed for the character dimension formula

At Γ₁(N), for N ≥ 5 and k ≥ 3, the dimension of the constant terms is the
number of projective cusps in either parity. Thus the whole-space lower bound
in the upstream FLT theorem for modular forms supplies the required lower
bound on cusp forms. -/

@[expose] public noncomputable section

open scoped MatrixGroups DirectSum
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

open Classical in
/-- The parity-selected boundary contribution summed over all characters. -/
theorem sum_characterBoundaryCount (k : ℕ) (hN : 5 ≤ N) :
    (∑ α : (ZMod N)ˣ →* ℂˣ, characterBoundaryCount k α) =
      (Nat.card (cycles (projectiveClosure (Gamma1 N)) T) : ℤ) := by
  classical
  let w (α : (ZMod N)ˣ →* ℂˣ) : ℤ := singularCycleCount T α.ker
  have hw (H : Subgroup (ZMod N)ˣ) : fixedSum w H = (Nat.card (cycles (gammaH H) T) : ℤ) := by
    rw [card_cycles_gammaH, Nat.cast_sum]
    rfl
  have hbot (v : ((ZMod N)ˣ →* ℂˣ) → ℤ) : fixedSum v ⊥ = ∑ α, v α :=
    Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun α : (ZMod N)ˣ →* ℂˣ ↦
      (bot_le : (⊥ : Subgroup (ZMod N)ˣ) ≤ α.ker)) _ _ (fun _ ↦ rfl)
  have he := fixedSum_even_part w (⊥ : Subgroup (ZMod N)ˣ)
  rw [hbot, hw, gammaH_addMinusOne_bot] at he
  by_cases hp : Even k
  · simpa only [characterBoundaryCount, ite_eq_left hp] using he
  · have hall := hw (⊥ : Subgroup (ZMod N)ˣ)
    rw [hbot, gammaH_bot, gamma1_card_cycles_translation hN, Nat.cast_mul, Nat.cast_ofNat] at hall
    simp only [characterBoundaryCount, ite_eq_right hp, Finset.sum_sub_distrib]
    change (∑ α, w α) - (∑ α, if -1 ∈ α.ker then w α else 0) = _
    rw [he, hall]
    ring

private theorem sum_finrank_internal {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (V : ι → Submodule ℂ W)
    (hd : DirectSum.IsInternal V) :
    (∑ j, (Module.finrank ℂ (V j) : ℤ)) = Module.finrank ℂ W := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hd
  exact_mod_cast (Module.finrank_directSum ℂ (fun j ↦ ↥(V j))).symm.trans e.finrank_eq

/-- The codimension of cusp forms on Γ₁(N) is the number of projective cusps. -/
theorem finrank_modular_gamma1_eq_cusp_add (k : ℕ) (hk : 3 ≤ k) (hN : 5 ≤ N) :
    Module.finrank ℂ (ModularForm (Gamma1 N) k) = Module.finrank ℂ (CuspForm (Gamma1 N) k) +
      Nat.card (DoubleCoset.Quotient (Gamma1 N : Set SL(2, ℤ))
        (projectiveClosure (Subgroup.zpowers T) : Set SL(2, ℤ))) := by
  classical
  rw [← card_projective_cusps_eq_doubleCoset]
  have h : (Module.finrank ℂ (ModularForm (Gamma1 N) k) : ℤ) =
      Module.finrank ℂ (CuspForm (Gamma1 N) k) +
        (Nat.card (cycles (projectiveClosure (Gamma1 N)) T) : ℤ) := by
    rw [← sum_finrank_internal _ (isInternal_modFormCharSpace (k : ℤ)),
      ← sum_finrank_internal _ (isInternal_cuspFormCharSpace (k : ℤ)),
      ← sum_characterBoundaryCount k hN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ finrank_modFormCharSpace_eq_cusp_add_boundaryCount k hk α
  exact_mod_cast h

end WeightTwoCusps.CharacterDimension
