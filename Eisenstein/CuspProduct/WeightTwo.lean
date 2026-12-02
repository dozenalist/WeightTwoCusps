module

public import Eisenstein.CuspProduct.Vanishing
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.ConstantTerm
import Mathlib.Tactic

/-! # Products with the corrected weight-two Eisenstein series -/

@[expose] public noncomputable section

open scoped MatrixGroups
open ModularForm TauCeti.EisensteinSeries

namespace WeightTwoCusps.Eisenstein

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic] {k : ℤ}

/-- The zero cusps of the corrected series are detected by an integer gcd.
The hypothesis on underlying functions also permits restriction to a common level. -/
theorem constantTermAt_eq_zero_iff_correctedE2 (t : ℕ) [NeZero t] (E : ModularForm Γ 2)
    (hE : ⇑E = ⇑(correctedE2 t)) (γ : SL(2, ℤ)) :
    constantTermAt γ E = 0 ↔ Int.gcd (γ 1 0) t ^ 2 = t := by
  have he : constantTermAt γ E = constantTermAt γ (correctedE2 t) := by
    simp only [constantTermAt_eq_valueAtInfty, coe_translate, hE]
  rw [he, constantTermAt_correctedE2, sub_eq_zero, eq_comm, div_eq_iff
    (Nat.cast_ne_zero.mpr (NeZero.ne t) : (t : ℂ) ≠ 0), one_mul]
  norm_cast

/-- The other factor has to vanish precisely at the cusps left uncovered by the correction. -/
theorem correctedE2_mul_mem_cuspFormSubmodule_iff (t : ℕ) [NeZero t] (E : ModularForm Γ 2)
    (hE : ⇑E = ⇑(correctedE2 t)) (f : ModularForm Γ k) :
    E.mul f ∈ cuspFormSubmodule Γ (2 + k) ↔ ∀ γ : SL(2, ℤ),
      Int.gcd (γ 1 0) t ^ 2 ≠ t → constantTermAt γ f = 0 := by
  classical
  simp only [mul_mem_cuspFormSubmodule_iff, constantTermAt_eq_zero_iff_correctedE2 t E hE,
    ← or_iff_not_imp_left]

/-- A correction of nonsquare index has no zero constant term at any cusp. -/
theorem correctedE2_mul_mem_cuspFormSubmodule_iff_of_not_isSquare (t : ℕ) [NeZero t]
    (ht : ¬ IsSquare t) (E : ModularForm Γ 2) (hE : ⇑E = ⇑(correctedE2 t))
    (f : ModularForm Γ k) :
    E.mul f ∈ cuspFormSubmodule Γ (2 + k) ↔ f ∈ cuspFormSubmodule Γ k := by
  rw [correctedE2_mul_mem_cuspFormSubmodule_iff t E hE,
    mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  exact forall_congr' fun γ ↦ ⟨fun h ↦ h fun he ↦
    ht ⟨_, he.symm.trans (sq _)⟩, fun h _ ↦ h⟩

/-- The correction has nonzero constant term at infinity for every index greater than one. -/
theorem constantTermAt_one_eq_zero_iff_correctedE2 (t : ℕ) [NeZero t] (E : ModularForm Γ 2)
    (hE : ⇑E = ⇑(correctedE2 t)) : constantTermAt 1 E = 0 ↔ t = 1 := by
  rw [constantTermAt_eq_zero_iff_correctedE2 t E hE]
  change Int.gcd 0 (t : ℤ) ^ 2 = t ↔ t = 1
  simp only [Int.gcd, Int.natAbs_zero, Int.natAbs_natCast, Nat.gcd_zero_left]
  constructor
  · intro h
    exact mul_left_cancel₀ (NeZero.ne t) (show t * t = t * 1 by simpa only [← sq, mul_one] using h)
  · rintro rfl
    rfl

/-- Two corrected weight-two series on a common level have cuspidal product exactly when
one correction has index one (and is identically zero). -/
theorem correctedE2_mul_correctedE2_mem_iff (t s : ℕ) [NeZero t] [NeZero s]
    (E F : ModularForm Γ 2) (hE : ⇑E = ⇑(correctedE2 t)) (hF : ⇑F = ⇑(correctedE2 s)) :
    E.mul F ∈ cuspFormSubmodule Γ (2 + 2) ↔ t = 1 ∨ s = 1 := by
  rw [mul_mem_cuspFormSubmodule_iff]
  constructor
  · intro h
    exact (h 1).imp (constantTermAt_one_eq_zero_iff_correctedE2 t E hE).mp
      (constantTermAt_one_eq_zero_iff_correctedE2 s F hF).mp
  · intro h γ
    rw [constantTermAt_eq_zero_iff_correctedE2 t E hE,
      constantTermAt_eq_zero_iff_correctedE2 s F hF]
    rcases h with ht | hs
    · left
      simp [ht, Int.gcd]
    · right
      simp [hs, Int.gcd]

end WeightTwoCusps.Eisenstein
