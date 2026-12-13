module

public import Eisenstein.ProductBasisForm
import Eisenstein.CuspProduct.Corrected
import Dimension.Gamma_0.Index

/-! # Weight-two dilations in the ordinary Eisenstein catalogue -/

public noncomputable section

open UpperHalfPlane
open scoped MatrixGroups ModularForm
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The uncorrected dilation in first-coefficient normalization, equal to `-E₂(tz)/24`. -/
abbrev rawWeightTwoDilate (t : ℕ+) : ℍ → ℂ :=
  series 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t levelOne_parity_two

private theorem correction_apply (t : ℕ+) (z : ℍ) :
    productFactor 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t z =
      rawWeightTwoDilate 1 z - (t : ℕ) * rawWeightTwoDilate t z := by
  rw [productFactor, ite_eq_left (by decide)]
  exact (series_two_sub_dilate t z).symm

/-- At dilation one the search's corrected factor is identically zero. -/
theorem weightTwoCorrection_one :
    productFactor 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1 = 0 := by
  funext z
  simp [correction_apply]

private theorem sum_weightTwoDilates_split (ds : Finset ℕ+) (c : ℕ+ → ℂ) :
    ∑ t ∈ ds, c t • rawWeightTwoDilate t =
      (∑ t ∈ ds, c t / (t : ℕ)) • rawWeightTwoDilate 1 +
        ∑ t ∈ ds, (-(c t / (t : ℕ))) •
          productFactor 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t := by
  funext z
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, correction_apply]
  have term (t : ℕ+) :
      -(c t / (t : ℕ)) * (rawWeightTwoDilate 1 z - (t : ℕ) * rawWeightTwoDilate t z) =
        c t * rawWeightTwoDilate t z - (c t / (t : ℕ)) * rawWeightTwoDilate 1 z := by
    have ht : ((t : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr t.ne_zero
    field_simp
    ring
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  abel

/-- When the anomalous coefficient vanishes, a sum of raw weight-two dilations is explicitly
the sum of corrected factors with coefficients `-c(t)/t`. -/
theorem sum_weightTwoDilates_eq_corrected (ds : Finset ℕ+) (c : ℕ+ → ℂ)
    (cancel : ∑ t ∈ ds, c t / (t : ℕ) = 0) :
    ∑ t ∈ ds, c t • rawWeightTwoDilate t =
      ∑ t ∈ ds, (-(c t / (t : ℕ))) •
        productFactor 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t := by
  rw [sum_weightTwoDilates_split ds c, cancel, zero_smul, zero_add]

/-- For dilations dividing the level, only the conductor-one corrected factors at
dilations greater than one are necessary. -/
theorem sum_weightTwoDilates_mem_corrected_span {N : ℕ} (ds : Finset ℕ+) (c : ℕ+ → ℂ)
    (level : ∀ t ∈ ds, (t : ℕ) ∣ N) (cancel : ∑ t ∈ ds, c t / (t : ℕ) = 0) :
    ∑ t ∈ ds, c t • rawWeightTwoDilate t ∈ Submodule.span ℂ
      {f : ℍ → ℂ | ∃ t : ℕ+, (t : ℕ) ∣ N ∧ 1 < (t : ℕ) ∧
        f = productFactor 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t} := by
  rw [sum_weightTwoDilates_eq_corrected ds c cancel]
  apply Submodule.sum_mem
  intro t ht
  by_cases one : t = 1
  · simp [one, weightTwoCorrection_one]
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    have h : (t : ℕ) ≠ 1 := fun e => one (Subtype.ext e)
    exact ⟨t, level t ht, lt_of_le_of_ne t.pos (Ne.symm h), rfl⟩

open CongruenceSubgroup Matrix.SpecialLinearGroup in
/-- Modularity forces cancellation of the weight-two anomaly. The lower unipotent
matrix with lower-left entry `N` detects the uncancelled multiple of `E₂`. -/
theorem weightTwoDilates_moment_of_modular {N : ℕ} [NeZero N] (ds : Finset ℕ+)
    (c : ℕ+ → ℂ) (level : ∀ t ∈ ds, (t : ℕ) ∣ N) (F : ModularForm (Gamma1 N) 2)
    (hF : (F : ℍ → ℂ) = ∑ t ∈ ds, c t • rawWeightTwoDilate t) :
    ∑ t ∈ ds, c t / (t : ℕ) = 0 := by
  let γ := CongruenceIndex.mkSL 1 0 N 1 (by simp)
  have hg : γ ∈ Gamma1 N := by
    apply (Gamma1_mem N _).2
    simp [γ, CongruenceIndex.mkSL]
  have inv (G : ModularForm (Gamma1 N) 2) : (G : ℍ → ℂ) ∣[(2 : ℤ)] γ = G := by
    rw [ModularForm.SL_slash, TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    exact G.slash_action_eq' _ ⟨γ, hg, rfl⟩
  let P (t : ℕ+) := productFactor 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t
  have corr (t : ℕ+) (ht : t ∈ ds) : P t ∣[(2 : ℤ)] γ = P t := by
    have h := inv ((-1/24 : ℂ) • correctedE2AtGamma1 N t (level t ht))
    unfold P
    rw [productFactor, ite_eq_left (by decide)]
    simpa only [FunLike.coe_smul, coe_correctedE2AtGamma1] using h
  let s := ∑ t ∈ ds, c t / (t : ℕ)
  have eq := inv F
  rw [hF, sum_weightTwoDilates_split] at eq
  change (s • rawWeightTwoDilate 1 + ∑ t ∈ ds, -(c t / (t : ℕ)) • P t) ∣[(2 : ℤ)] γ =
    s • rawWeightTwoDilate 1 + ∑ t ∈ ds, -(c t / (t : ℕ)) • P t at eq
  simp only [SlashAction.add_slash, SlashAction.sum_slash, ModularForm.SL_smul_slash] at eq
  have fixed : (∑ t ∈ ds, -(c t / (t : ℕ)) • (P t ∣[(2 : ℤ)] γ)) =
      ∑ t ∈ ds, -(c t / (t : ℕ)) • P t :=
    Finset.sum_congr rfl (fun t ht => by rw [corr t ht])
  rw [fixed, add_left_inj] at eq
  have raw : rawWeightTwoDilate 1 = (-1 / 24 : ℂ) • _root_.EisensteinSeries.E2 :=
    funext series_two_trivial
  rw [raw, ModularForm.SL_smul_slash, _root_.EisensteinSeries.E2_slash_action] at eq
  let z := UpperHalfPlane.I
  have eval := congrFun eq z
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at eval
  have hz : riemannZeta (2 : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hc : (γ 1 0 : ℤ) ≠ 0 := by change (N : ℤ) ≠ 0; exact_mod_cast NeZero.ne N
  have defect : _root_.EisensteinSeries.D2 γ z ≠ 0 := by
    unfold _root_.EisensteinSeries.D2
    apply div_ne_zero _ (denom_ne_zero _ _)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) (Int.cast_ne_zero.mpr hc)
  change s = 0
  by_contra hs
  have cancelled := (mul_right_inj' hs).mp eval
  have nonzero : (1 / (2 * riemannZeta 2)) * _root_.EisensteinSeries.D2 γ z ≠ 0 :=
    mul_ne_zero (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hz)) defect
  exact nonzero (sub_eq_self.mp ((mul_right_inj' (by norm_num : (-1 / 24 : ℂ) ≠ 0)).mp cancelled))

open CongruenceSubgroup in
/-- Every modular linear combination of raw principal dilations at level `N` belongs to
the span of the corrected weight-two factors admitted by the search. -/
theorem modular_weightTwoDilates_mem_corrected_span {N : ℕ} [NeZero N] (ds : Finset ℕ+)
    (c : ℕ+ → ℂ) (level : ∀ t ∈ ds, (t : ℕ) ∣ N) (F : ModularForm (Gamma1 N) 2)
    (hF : (F : ℍ → ℂ) = ∑ t ∈ ds, c t • rawWeightTwoDilate t) :
    (F : ℍ → ℂ) ∈ Submodule.span ℂ
      {f : ℍ → ℂ | ∃ t : ℕ+, (t : ℕ) ∣ N ∧ 1 < (t : ℕ) ∧
        f = productFactor 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t} := by
  rw [hF]
  exact sum_weightTwoDilates_mem_corrected_span ds c level
    (weightTwoDilates_moment_of_modular ds c level F hF)

open CongruenceSubgroup Filter in
open scoped Topology in
/-- Even after omitting the constant coefficient, a scalar multiple of the raw full-level
weight-two series can be the Fourier row of a modular form only if the scalar is zero. -/
theorem eq_zero_of_positive_coeff_rawWeightTwo {N : ℕ} [NeZero N]
    (F : ModularForm (Gamma1 N) 2) (a : ℂ)
    (coeff : ∀ n : ℕ+, (qExpansion 1 F).coeff n =
      a * fourierCoeff 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1 n) :
    a = 0 := by
  let A (n : ℕ) := fourierCoeff 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1 n
  let b := (qExpansion 1 F).coeff 0 - a * A 0
  have rep : (F : ℍ → ℂ) = a • rawWeightTwoDilate 1 + Function.const ℍ b := by
    funext z
    have hg := ModularForm.hasSum_qExpansion F one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N) z
    have hr := (hasSum_series 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
      1 levelOne_parity_two z).mul_left a
    have hc := hr.add (hasSum_ite_eq (0 : ℕ) b)
    apply hg.unique
    apply hc.congr_fun
    intro n
    by_cases hz : n = 0
    · simp [hz, A, b, smul_eq_mul]
    · simp only [hz, ite_false, add_zero, smul_eq_mul, ← mul_assoc]
      exact congrArg (· * Function.Periodic.qParam 1 z ^ n) (coeff ⟨n, Nat.pos_of_ne_zero hz⟩)
  let γ := CongruenceIndex.mkSL 1 0 N 1 (by simp)
  have hg : γ ∈ Gamma1 N := (Gamma1_mem N _).2 (by simp [γ, CongruenceIndex.mkSL])
  have slash : (F : ℍ → ℂ) ∣[(2 : ℤ)] γ = F := by
    rw [ModularForm.SL_slash, TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    exact F.slash_action_eq' _ ⟨γ, hg, rfl⟩
  have hc : (γ 1 0 : ℤ) ≠ 0 := by change (N : ℤ) ≠ 0; exact_mod_cast NeZero.ne N
  let K := (2 * Real.pi * Complex.I * (γ 1 0) : ℂ)
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hc)
  have inv : Tendsto (fun z : ℍ => (denom γ z)⁻¹) atImInfty (𝓝 0) := by
    have h := (TauCeti.EisensteinSeries.tendsto_D2_atImInfty γ).const_mul K⁻¹
    change Tendsto (fun z : ℍ => K⁻¹ * (K / denom γ z)) atImInfty (𝓝 (K⁻¹ * 0)) at h
    simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hK, one_mul, mul_zero] using h
  have lim₀ : Tendsto ((Function.const ℍ b) ∣[(2 : ℤ)] γ) atImInfty (𝓝 0) := by
    have h : Tendsto (fun z : ℍ => b * (denom γ z)⁻¹ ^ 2) atImInfty (𝓝 0) := by
      simpa using (inv.pow 2).const_mul b
    exact h.congr' (Filter.Eventually.of_forall (fun z => by
      simp [ModularForm.SL_slash_apply, Function.const_apply, zpow_neg]))
  have raw : rawWeightTwoDilate 1 = (-1 / 24 : ℂ) • _root_.EisensteinSeries.E2 :=
    funext series_two_trivial
  rw [rep, raw, SlashAction.add_slash, ModularForm.SL_smul_slash,
    ModularForm.SL_smul_slash] at slash
  have lhs := ((TauCeti.EisensteinSeries.tendsto_E2_slash_atImInfty γ).const_smul
    (-1/24 : ℂ)).const_smul a
  have rhs := (_root_.EisensteinSeries.tendsto_E2_atImInfty.const_smul (-1/24 : ℂ)).const_smul a
  have both := tendsto_nhds_unique
    ((lhs.add lim₀).congr' (Filter.Eventually.of_forall (congrFun slash)))
    (rhs.add (tendsto_const_nhds (x := b)))
  have hb : b = 0 := add_left_cancel both.symm
  have eq : (F : ℍ → ℂ) = ∑ t ∈ ({1} : Finset ℕ+), a • rawWeightTwoDilate t := by
    rw [rep, hb]
    simp [Function.const_zero]
  simpa using weightTwoDilates_moment_of_modular {1} (fun _ => a) (by simp) F eq

end WeightTwoCusps.Eisenstein.CuspBasis.Search
