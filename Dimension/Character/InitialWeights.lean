module

public import Dimension.Character.JetBound
import Mathlib.Tactic

/-! # Reduction of the universal formula to weights two through twenty-six -/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm Topology
open UpperHalfPlane Filter

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem vanishing_mul_iff_of_limit_ne_zero {a b : ℍ → ℂ} {L : ℂ}
    (hb : Tendsto b atImInfty (𝓝 L)) (hL : L ≠ 0) :
    IsZeroAtImInfty (a * b) ↔ IsZeroAtImInfty a := by
  change Tendsto (a * b) atImInfty (𝓝 0) ↔ Tendsto a atImInfty (𝓝 0)
  constructor
  · intro h
    have ht := h.div hb hL
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards [hb.eventually_ne hL] with z hz
    exact mul_div_cancel_right₀ _ hz
  · intro h
    change Tendsto (fun z ↦ a z * b z) atImInfty (𝓝 0)
    simpa only [zero_mul] using h.mul hb

/-- A level-one Eisenstein series with constant term one preserves the order of a
translated form at every cusp. This gives an injection between consecutive quotients. -/
theorem finrank_discriminantQuotient_mono (k : ℤ) (χ : DirichletCharacter ℂ N) :
    Module.finrank ℂ (discriminantQuotient k χ) ≤ Module.finrank ℂ (discriminantQuotient (k + 12) χ) := by
  let E : ModularForm 𝒮ℒ 12 := ModularForm.E (by decide : 3 ≤ 12)
  let m := mulWeightTwelve (k + 12) χ E
  let P := LinearMap.range (mulDiscriminant k χ)
  let Q := LinearMap.range (mulDiscriminant (k + 12) χ)
  have hE : Tendsto (⇑E) atImInfty (𝓝 1) := EisensteinSeries.tendsto_E_atImInfty
  have hc : Q.comap m = P := by
    ext f
    change m f ∈ LinearMap.range (mulDiscriminant (k + 12) χ) ↔ f ∈ LinearMap.range (mulDiscriminant k χ)
    rw [mem_range_mulDiscriminant_iff, mem_range_mulDiscriminant_iff]
    apply forall_congr'
    intro γ
    have he : ⇑(m f).val = ⇑f.val * ⇑E := rfl
    have hslash : ⇑E ∣[(12 : ℤ)] γ = ⇑E := E.slash_action_eq' _ ⟨γ, rfl⟩
    rw [he, ModularForm.mul_slash_SL2, hslash]
    have hr (v : ℍ → ℂ) : v * ⇑E / ModularForm.discriminant = (v / ModularForm.discriminant) * ⇑E :=
      funext fun z ↦ by simp only [Pi.div_apply, Pi.mul_apply]; ring
    rw [hr]
    exact vanishing_mul_iff_of_limit_ne_zero hE one_ne_zero
  let mQ := P.mapQ Q m hc.ge
  have hinj : Function.Injective mQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, hc]
    exact Submodule.mkQ_map_self _
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- At a fixed positive level and character, the all-weight Cohen–Oesterlé identity
is equivalent to the twenty-five exact rational identities at weights 2 through 26. -/
theorem finrank_eq_formula_iff_through_twentySix (K : CharacterKernel χ) :
    (∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains) ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ 26 →
        (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  constructor
  · exact fun h k hk _ ↦ h k hk
  intro base k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hsmall : k ≤ 26
    · exact base k hk hsmall
    obtain ⟨j, hj, rfl⟩ : ∃ j, 3 ≤ j ∧ k = (j + 12) + 12 := ⟨k - 24, by omega, by omega⟩
    by_cases hp : χ (-1) = (-1 : ℂ) ^ ((j + 12) + 12)
    · have h₁₂ : (-1 : ℂ) ^ (12 : ℕ) = 1 := by norm_num
      have hp' : χ (-1) = (-1 : ℂ) ^ j := by simpa only [pow_add, h₁₂, mul_one] using hp
      have hp'' : χ (-1) = (-1 : ℂ) ^ (j + 12) := by simpa only [pow_add, h₁₂, mul_one] using hp'
      have inc {i : ℕ} (hi : 3 ≤ i) (hc : χ (-1) = (-1 : ℂ) ^ i) :
          weightIncrement (N := N) i K.contains = indexTerm N := by
        simp [weightIncrement, (parityTest_iff K i).mpr hc, show i ≠ 2 by omega]
      have shift (i : ℕ) :
          (Module.finrank ℂ (cuspFormsWithCharacter (i + 12 : ℕ) χ) : ℚ) =
            (Module.finrank ℂ (cuspFormsWithCharacter i χ) : ℚ) + Module.finrank ℂ (discriminantQuotient i χ) := by
        exact_mod_cast finrank_add_twelve i χ
      have hstep := shift j
      rw [ih (j + 12) (by omega) (by omega), ih j (by omega) (by omega),
        formula_add_twelve, inc hj hp'] at hstep
      have hprev := (add_left_cancel hstep).symm
      have hmon : (Module.finrank ℂ (discriminantQuotient j χ) : ℚ) ≤
          Module.finrank ℂ (discriminantQuotient (j + 12 : ℕ) χ) := by
        exact_mod_cast finrank_discriminantQuotient_mono (j : ℤ) χ
      rw [hprev] at hmon
      have hnext := le_antisymm (finrank_discriminantQuotient_le_indexTerm (j + 12 : ℕ) χ) hmon
      rw [shift, ih (j + 12) (by omega) (by omega), hnext, formula_add_twelve (j + 12),
        inc (by omega) hp'']
    · rw [finrank_cuspFormsWithCharacter_of_parity (k := ((j + 12 + 12 : ℕ) : ℤ))
          (by simpa only [zpow_natCast] using hp), formula,
        ite_eq_right ((parityTest_iff K _).not.mpr hp), Nat.cast_zero]

/-- Exact dimensions in the initial range certify the executable formula at every weight. -/
theorem finrank_eq_cuspDim_of_initial_weights (K : CharacterKernel χ)
    (base : ∀ k : ℕ, 2 ≤ k → k ≤ 26 →
      (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains)
    (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = cuspDim k hk K := by
  have h := (finrank_eq_formula_iff_through_twentySix K).mpr base k hk
  rw [cuspDim, ← h, Nat.floor_natCast]

end WeightTwoCusps.CharacterDimension
