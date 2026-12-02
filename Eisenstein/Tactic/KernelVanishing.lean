module

public import Eisenstein.Tactic.Valence
public import Dimension.Character.BoundaryValues

/-! # Small-weight vanishing from the cusps of the character kernel -/

@[expose] public noncomputable section

open scoped MatrixGroups
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.Eisenstein

open CharacterDimension

/-- When every cusp of `Γ₀(N)` is singular for the character, each lifts to
`[Γ₀ : Γ_H]` strict translation orbits on the kernel group. -/
theorem kernel_cusp_count_of_singular {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    (hsing : cuspTerm K.contains = gamma0CuspCount N) :
    Nat.card (cycles (gammaH χ.toUnitHom.ker) T) = gamma0CuspCount N * χ.toUnitHom.ker.index := by
  classical
  let H := χ.toUnitHom.ker
  let C := cycles (Gamma0 N) T
  let : Fintype C := Fintype.ofFinite _
  let D (c : C) := cycleInertia (Gamma0Map N).toHomUnits T c.out.out
  have hcard : Nat.card C = gamma0CuspCount N := gamma0GeometricCuspCount_eq_cuspCount N
  have hs : Nat.card {c : C // D c ≤ H} = Nat.card C :=
    (singularCycleCount_T K).trans (hsing.trans hcard.symm)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    ← Finset.card_univ] at hs
  have hall (c : C) : D c ≤ H := (Finset.card_filter_eq_iff.mp hs) c (Finset.mem_univ c)
  let : Finite (cycles (((H.comap (Gamma0Map N).toHomUnits).map (Gamma0 N).subtype)) T) :=
    inferInstanceAs (Finite (cycles (gammaH H) T))
  have hcount := card_cycles_intermediate (Gamma0Map N).toHomUnits H
    Gamma0Map_toHomUnits_surjective T
  change Nat.card (cycles (gammaH H) T) = ∑ c : C, (D c ⊔ H).index at hcount
  simp only [sup_of_le_right (hall _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, hcard, Nat.cast_id] at hcount
  exact hcount

/-- Vanishing follows when the cusp contribution exceeds total valence. -/
theorem finrank_zero_of_singular_cusps {N : ℕ} [NeZero N] {k : ℤ}
    {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    (hsing : cuspTerm K.contains = gamma0CuspCount N)
    (hdegree : (k : ℚ) * CongruenceIndex.psi N < 12 * (gamma0CuspCount N : ℚ)) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = 0 := by
  let H := χ.toUnitHom.ker
  have hcount := kernel_cusp_count_of_singular K hsing
  have hz : Module.finrank ℂ (CuspForm (gammaH H) k) = 0 := by
    apply finrank_zero_iff_forall_zero.mpr
    intro f
    apply DFunLike.coe_injective
    by_contra hf
    have hle := cusp_mass_le_weight_index f hf
    rw [translation_orbit_card, hcount, index_gammaH, Nat.cast_mul, Nat.cast_mul,
      CongruenceIndex.Gamma0_index'] at hle
    have hpos : (0 : ℚ) < H.index := by
      rw [Subgroup.index_eq_card]
      exact_mod_cast Nat.card_pos (α := (ZMod N)ˣ ⧸ H)
    apply hle.not_gt
    convert mul_lt_mul_of_pos_right hdegree hpos using 1 <;> ring
  have hle := Submodule.finrank_mono (charSpace_le_fixedDiamond k H χ.toUnitHom le_rfl)
  rw [finrank_fixedDiamond, hz] at hle
  exact Nat.eq_zero_of_le_zero hle

end WeightTwoCusps.Eisenstein
