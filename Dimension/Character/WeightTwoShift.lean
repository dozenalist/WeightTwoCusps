module

public import Dimension.Character.InitialWeights
public import Dimension.Character.Specializations
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.ConstantTerm
import Mathlib.Tactic

/-! # Certification at weights two through sixteen -/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm Topology
open CongruenceSubgroup UpperHalfPlane Filter Matrix.SpecialLinearGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- Raise the weight on the target of multiplication by the discriminant using
a weight-two modular form with trivial character. -/
private def raiseTarget (k : ℤ) (χ : DirichletCharacter ℂ N) (A : ModularForm (Gamma0 N) 2) :
    cuspFormsWithCharacter (k + 12) χ →ₗ[ℂ] cuspFormsWithCharacter ((k + 2) + 12) χ where
  toFun f := ⟨CuspForm.mcast (by omega : (k + 12) + 2 = (k + 2) + 12)
    (f.val.mulModularForm (ModularForm.restrict (Subgroup.map_mono (f := mapGL ℝ) (Gamma1_in_Gamma0 N)) A)), by
    apply mem_cuspFormsWithCharacter_iff.mpr
    intro g
    change ((⇑f.val * ⇑A) ∣[(k + 2) + 12] (mapGL ℝ (g : SL(2, ℤ)))) =
      χ (Gamma0Map N g) • (⇑f.val * ⇑A)
    have hA : ⇑A ∣[(2 : ℤ)] (mapGL ℝ (g : SL(2, ℤ))) = ⇑A := A.slash_action_eq' _ ⟨g.val, g.property, rfl⟩
    rw [show (k + 2) + 12 = (k + 12) + 2 by ring, ModularForm.mul_slash,
      (mem_cuspFormsWithCharacter_iff.mp f.property) g]
    simp [hA]⟩
  map_add' f g := Subtype.ext (CuspForm.ext fun z ↦ add_mul (f.val z) (g.val z) _)
  map_smul' a f := Subtype.ext (CuspForm.ext fun z ↦ mul_assoc a (f.val z) _)

/-- At positive level greater than one, every prime divisor supplies a weight-two
form with nonzero constant term at every cusp. Consecutive same-parity
discriminant quotients therefore have nondecreasing dimensions. -/
theorem finrank_discriminantQuotient_le_add_two (hN : N ≠ 1) (k : ℤ) (χ : DirichletCharacter ℂ N) :
    Module.finrank ℂ (discriminantQuotient k χ) ≤ Module.finrank ℂ (discriminantQuotient (k + 2) χ) := by
  let p := N.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hN
  let : NeZero p := ⟨hp.ne_zero⟩
  let A := ModularForm.restrict (Subgroup.map_mono (f := mapGL ℝ) (Gamma0_le_Gamma0_of_dvd (Nat.minFac_dvd N)))
    (TauCeti.EisensteinSeries.correctedE2 p)
  let m := raiseTarget k χ A
  let P := LinearMap.range (mulDiscriminant k χ)
  let Q := LinearMap.range (mulDiscriminant (k + 2) χ)
  have hc : Q.comap m = P := by
    ext f
    change m f ∈ LinearMap.range (mulDiscriminant (k + 2) χ) ↔ f ∈ LinearMap.range (mulDiscriminant k χ)
    rw [mem_range_mulDiscriminant_iff, mem_range_mulDiscriminant_iff]
    apply forall_congr'
    intro γ
    have hlim := TauCeti.EisensteinSeries.tendsto_correctedE2_slash_atImInfty p γ
    have hn : 1 - (Int.gcd (γ 1 0) p : ℂ) ^ 2 / p ≠ 0 := by
      intro hz
      have he : (Int.gcd (γ 1 0) p : ℂ) ^ 2 = p := by
        have := (div_eq_iff (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)).mp (sub_eq_zero.mp hz).symm
        simpa only [one_mul] using this
      have hn : (Int.gcd (γ 1 0) p) ^ 2 = p := by exact_mod_cast he
      have hd : Int.gcd (γ 1 0) p ∣ p := ⟨_, hn.symm.trans (sq _)⟩
      rcases hp.eq_one_or_self_of_dvd _ hd with hh | hh
      · rw [hh, one_pow] at hn
        exact hp.ne_one hn.symm
      · rw [hh, sq] at hn
        have hlt : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
        simp only [mul_one, hn, lt_self_iff_false] at hlt
    have hf : ⇑(m f).val = ⇑f.val * ⇑A := rfl
    rw [hf, show (k + 2) + 12 = (k + 12) + 2 by ring, ModularForm.mul_slash_SL2]
    have hr (a b : ℍ → ℂ) : a * b / ModularForm.discriminant = (a / ModularForm.discriminant) * b :=
      funext fun z ↦ by simp only [Pi.mul_apply, Pi.div_apply]; ring
    rw [hr]
    exact vanishing_mul_iff_of_limit_ne_zero hlim hn
  let mQ := P.mapQ Q m hc.ge
  have hinj : Function.Injective mQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, hc]
    exact Submodule.mkQ_map_self _
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- For every positive level and character the all-weight exact formula is equivalent
to the fifteen identities at weights `2,…,16`. -/
theorem finrank_eq_formula_iff_through_sixteen (K : CharacterKernel χ) :
    (∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains) ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ 16 →
        (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  refine ⟨fun h k hk _ ↦ h k hk, fun base ↦ ?_⟩
  by_cases hN : N = 1
  · subst N
    obtain rfl := DirichletCharacter.level_one χ
    intro k hk
    have h := finrank_eq_cuspDim_levelOne K k hk
    have hq := (formula_independent_of_kernel k K (CharacterKernel.trivial 1)).trans (formula_levelOne k hk)
    rw [cuspDim, hq, Nat.floor_natCast] at h
    rw [hq, h]
  have shift (i : ℕ) :
      (Module.finrank ℂ (cuspFormsWithCharacter (i + 12 : ℕ) χ) : ℚ) =
      (Module.finrank ℂ (cuspFormsWithCharacter i χ) : ℚ) + Module.finrank ℂ (discriminantQuotient i χ) := by
    exact_mod_cast finrank_add_twelve i χ
  have inc (i : ℕ) (hi : 3 ≤ i) (hc : χ (-1) = (-1 : ℂ) ^ i) :
      weightIncrement (N := N) i K.contains = indexTerm N := by
    simp [weightIncrement, (parityTest_iff K i).mpr hc, show i ≠ 2 by omega]
  have stable (i : ℕ) : 3 ≤ i → χ (-1) = (-1 : ℂ) ^ i →
      (Module.finrank ℂ (discriminantQuotient i χ) : ℚ) = indexTerm N := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hp
      by_cases hs : i ≤ 4
      · have h := shift i
        rw [base (i + 12) (by omega) (by omega), base i (by omega) (by omega), formula_add_twelve, inc i hi hp] at h
        exact (add_left_cancel h).symm
      obtain ⟨j, hj, rfl⟩ : ∃ j, 3 ≤ j ∧ i = j + 2 := ⟨i - 2, by omega, by omega⟩
      have hjp : χ (-1) = (-1 : ℂ) ^ j := by simpa only [pow_add, neg_one_sq, mul_one] using hp
      have hle : (Module.finrank ℂ (discriminantQuotient j χ) : ℚ) ≤
          Module.finrank ℂ (discriminantQuotient (j + 2 : ℕ) χ) := by
        exact_mod_cast finrank_discriminantQuotient_le_add_two hN (j : ℤ) χ
      rw [ih j (by omega) hj hjp] at hle
      exact le_antisymm (finrank_discriminantQuotient_le_indexTerm _ χ) hle
  apply (finrank_eq_formula_iff_through_twentySix K).mpr
  intro k hk hu
  by_cases hs : k ≤ 16
  · exact base k hk hs
  obtain ⟨i, hi, rfl⟩ : ∃ i, 5 ≤ i ∧ k = i + 12 := ⟨k - 12, by omega, by omega⟩
  by_cases hp : χ (-1) = (-1 : ℂ) ^ (i + 12)
  · have hp' : χ (-1) = (-1 : ℂ) ^ i := by
      simpa only [pow_add, show (-1 : ℂ) ^ (12 : ℕ) = 1 by norm_num, mul_one] using hp
    rw [shift, base i (by omega) (by omega), stable i (by omega) hp', formula_add_twelve, inc i (by omega) hp']
  · rw [finrank_cuspFormsWithCharacter_of_parity (k := ((i + 12 : ℕ) : ℤ))
        (by simpa only [zpow_natCast] using hp), formula, ite_eq_right ((parityTest_iff K _).not.mpr hp),
      Nat.cast_zero]

theorem finrank_eq_cuspDim_of_weights_through_sixteen (K : CharacterKernel χ)
    (base : ∀ k : ℕ, 2 ≤ k → k ≤ 16 →
      (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains)
    (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = cuspDim k hk K := by
  have h := (finrank_eq_formula_iff_through_sixteen K).mpr base k hk
  rw [cuspDim, ← h, Nat.floor_natCast]

end WeightTwoCusps.CharacterDimension
