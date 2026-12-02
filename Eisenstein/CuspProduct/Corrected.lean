module

public import Eisenstein.CuspProduct.WeightTwo
public import Eisenstein.CuspProduct.Support
public import Eisenstein.CuspProduct.Explicit

/-! # A finite cusp test for a weight-two correction times a character Eisenstein series -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti.EisensteinSeries

namespace WeightTwoCusps.Eisenstein

variable {N k : ℕ}

/-- The corrected series of index `t`, regarded as a form on the common group `Γ₁(N)`. -/
def correctedE2AtGamma1 (N t : ℕ) [NeZero t] (ht : t ∣ N := by decide) :
    ModularForm (Gamma1 N) 2 :=
  ModularForm.restrict (Subgroup.map_mono (f := mapGL ℝ)
    ((Gamma1_in_Gamma0 N).trans (Gamma0_le_Gamma0_of_dvd ht))) (correctedE2 t)

@[simp] theorem coe_correctedE2AtGamma1 (t : ℕ) [NeZero t] (ht : t ∣ N) :
    ⇑(correctedE2AtGamma1 N t ht) = ⇑(correctedE2 t) := rfl

/-- The correction vanishes at all denominator divisors where `a` can have a constant term. -/
abbrev CorrectedCuspSupports (t : ℕ) (a : CharIndex N k) : Prop :=
  ∀ d ∈ N.divisors, AllowsDenominator a d → (d.gcd t) ^ 2 = t

variable [NeZero N]

/-- The finite support check covers all integral cusp matrices. -/
theorem corrected_charIndex_constants (t : ℕ) [NeZero t] (ht : t ∣ N) (a : CharIndex N k)
    (hk : 3 ≤ (k : ℤ)) (hs : CorrectedCuspSupports t a) (γ : SL(2, ℤ)) :
    constantTermAt γ (correctedE2AtGamma1 N t ht) = 0 ∨ constantTermAt γ (a.form hk) = 0 := by
  by_cases h : constantTermAt γ (a.form hk) = 0
  · exact Or.inr h
  · apply Or.inl
    apply (constantTermAt_eq_zero_iff_correctedE2 t (correctedE2AtGamma1 N t ht) rfl γ).mpr
    let c := (γ 1 0).natAbs
    have hc : AllowsDenominator a c := support_of_constantTermAt_ne_zero a hk γ h
    have hd := hs (c.gcd N) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right c N, NeZero.ne N⟩)
      (allowsDenominator_gcd_level a hc)
    simpa only [Int.gcd, Int.natAbs_natCast, Nat.gcd_assoc, Nat.gcd_eq_right ht, c] using hd

theorem charIndex_corrected_constants (t : ℕ) [NeZero t] (ht : t ∣ N) (a : CharIndex N k)
    (hk : 3 ≤ (k : ℤ)) (hs : CorrectedCuspSupports t a) (γ : SL(2, ℤ)) :
    constantTermAt γ (a.form hk) = 0 ∨ constantTermAt γ (correctedE2AtGamma1 N t ht) = 0 :=
  (corrected_charIndex_constants t ht a hk hs γ).symm

omit [NeZero N] in
theorem correctedE2AtGamma1_mem_charSpace (t : ℕ) [NeZero t] (ht : t ∣ N) :
    correctedE2AtGamma1 N t ht ∈ modFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) := by
  apply (mem_modFormCharSpace_iff_nebentypus ..).2
  intro γ
  change (⇑(correctedE2 t) ∣[(2 : ℤ)] (mapGL ℝ (γ : SL(2, ℤ)))) = _
  simpa only [MonoidHom.one_apply, Units.val_one, one_smul, coe_correctedE2AtGamma1] using!
    (correctedE2 t).slash_action_eq' _ ⟨γ.val, Gamma0_le_Gamma0_of_dvd ht γ.property, rfl⟩

end WeightTwoCusps.Eisenstein
