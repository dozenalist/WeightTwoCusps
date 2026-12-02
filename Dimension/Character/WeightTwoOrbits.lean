module

public import Dimension.Character.OrbitLifts
public import Dimension.Character.WeightTwo
import Mathlib.Tactic

/-! # The genus relation on an individual diamond character -/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

private theorem genus_relation_gammaH (H : Subgroup (ZMod N)ˣ) (he : -1 ∈ H) :
    2 * Module.finrank ℂ (CuspForm (gammaH H) 2) +
        Nat.card (cycles (gammaH H) S) + Nat.card (cycles (gammaH H) (S * T)) +
        Nat.card (cycles (gammaH H) T) = 2 + (gammaH H).index := by
  let Γ := gammaH H
  have hΓ := (Gamma_le_Gamma1 N).trans (gamma1_le_gammaH H)
  let d : Gamma0 N := ⟨-1, neg_one_mem_Gamma0 N⟩
  have hd : (Gamma0Map N).toHomUnits d = -1 := by
    apply Units.ext
    simp [d, Gamma0Map_apply]
  have hneg : (-1 : SL(2, ℤ)) ∈ Γ := ⟨d, (show (Gamma0Map N).toHomUnits d ∈ H from hd ▸ he), rfl⟩
  have hp := two_mul_finrank_cuspForms_eq_parabolicHoms_of_Gamma_le Γ (N * 2)
    (by have := NeZero.pos N; omega) ((Gamma_le_Gamma_of_dvd (Nat.dvd_mul_right N 2)).trans hΓ)
  have hc := parabolicHoms_finrank_add_cusps Γ hneg
  have hell := finrank_rationalHom_add_elliptic_orbits Γ hneg
  change Module.finrank ℚ _ + Nat.card (cycles Γ T) = _ at hc
  change Module.finrank ℚ (Additive Γ →+ ℚ) + Nat.card (cycles Γ S) +
    Nat.card (cycles Γ (S * T)) = _ at hell
  change 2 * Module.finrank ℂ (CuspForm Γ 2) + Nat.card (cycles Γ S) +
    Nat.card (cycles Γ (S * T)) + Nat.card (cycles Γ T) = 2 + Γ.index
  omega

/-- For a statistic constant on characters with the same kernel, vanishing of its
sums at the intermediate levels above one kernel implies vanishing at that character. -/
theorem eq_zero_of_fixedSum_eq_zero (w : ((ZMod N)ˣ →* ℂˣ) → ℤ) (α : (ZMod N)ˣ →* ℂˣ)
    (hw : ∀ β : (ZMod N)ˣ →* ℂˣ, β.ker = α.ker → w β = w α)
    (h : ∀ H : Subgroup (ZMod N)ˣ, α.ker ≤ H → fixedSum w H = 0) : w α = 0 := by
  classical
  have hs : kernelSum w α.ker = 0 := by
    rw [kernelSum_eq_moebius]
    apply Finset.sum_eq_zero
    intro s hs
    have hle : α.ker ≤ Subgroup.closure (s : Set (ZMod N)ˣ) := fun a ha ↦
      Subgroup.subset_closure ((Finset.mem_Ici.mp hs) (Set.mem_toFinset.mpr ha))
    rw [h _ hle, mul_zero]
  rw [kernelSum_eq_count_mul w α hw] at hs
  exact (mul_eq_zero.mp hs).resolve_left (kernelSum_one_pos α).ne'

open Classical in
/-- Twice the analytic dimension, with one boundary term for each base cycle on
which the stabilizer character is trivial. -/
theorem weightTwo_character_genus (α : (ZMod N)ˣ →* ℂˣ) (he : -1 ∈ α.ker) :
    2 * Module.finrank ℂ (cuspFormCharSpace 2 α) + singularCycleCount S α.ker +
      singularCycleCount (S * T) α.ker + singularCycleCount T α.ker =
      (if α = 1 then 2 else 0) + (Gamma0 N).index := by
  let w (β : (ZMod N)ˣ →* ℂˣ) : ℤ :=
    2 * Module.finrank ℂ (cuspFormCharSpace 2 β) + singularCycleCount S β.ker +
    singularCycleCount (S * T) β.ker + singularCycleCount T β.ker -
    ((if β.ker = ⊤ then 2 else 0) + ((Gamma0 N).index : ℤ))
  have hw : w α = 0 := by
    apply eq_zero_of_fixedSum_eq_zero w α
    · intro β h
      simp only [w, h, finrank_weightTwo_of_ker_eq β α h]
    intro H hH
    let A := {β : (ZMod N)ˣ →* ℂˣ // H ≤ β.ker}
    let oneChar : A := ⟨1, by simp⟩
    have hone (β : A) : β.val.ker = ⊤ ↔ β = oneChar :=
      MonoidHom.ker_eq_top_iff.trans ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    have hsum : (∑ β : A, if β.val.ker = ⊤ then (2 : ℤ) else 0) = 2 := by
      simp_rw [hone]
      rw [Finset.sum_eq_single oneChar]
      · simp
      · intro β _ h
        simp [h]
      · simp
    have hr := genus_relation_gammaH H (hH he)
    rw [finrank_gammaH_eq_sum, card_cycles_gammaH, card_cycles_gammaH, card_cycles_gammaH,
      index_gammaH, ← card_chars_trivialOn H] at hr
    have hr' := congrArg (Nat.cast : ℕ → ℤ) hr
    push_cast at hr'
    simp only [fixedSum, w, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  simp only [w, MonoidHom.ker_eq_top_iff, sub_eq_zero] at hw
  split_ifs at * <;> omega

end WeightTwoCusps.CharacterDimension
