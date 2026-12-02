module

public import Eisenstein.Fourier
public import Eisenstein.Bernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Subspace
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Positive

/-! # The bundled Eisenstein series and its q-expansion

The bundled forms use TauCeti's `Γ₁(N)` and lower-right-entry nebentypus.
The comparison below includes the constant coefficient.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open UpperHalfPlane DirichletCharacter TauCeti.EisensteinSeries Complex ZMod
open scoped Real

variable {u v N : ℕ} [NeZero N]

/-- The normalized Eisenstein series as a modular form of the prescribed character.
An index specifies the two primitive characters, parity, dilation and level divisibility. -/
abbrev modularForm {k : ℕ} (a : CharIndex N k) (hk : 3 ≤ (k : ℤ)) :=
  a.form hk

/-- Its character on `Γ₀(N)` is the product of the two characters raised to level `N`. -/
theorem modularForm_mem {k : ℕ} (a : CharIndex N k) (hk : 3 ≤ (k : ℤ)) :
    modularForm a hk ∈ modFormCharSpace (k : ℤ) a.nebentypus :=
  a.form_mem_modFormCharSpace hk

/-- The complete Fourier coefficient formula for the normalized, dilated modular form.
Only the character on the weighted divisor needs to be primitive. -/
theorem qExpansion_raised_coeff [NeZero u] [NeZero v]
    (k t : ℕ+) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ ((k : ℕ) : ℤ)) (hN : (t : ℕ) * (u * v) ∣ N)
    (hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ)) (hφ : φ.IsPrimitive) (n : ℕ) :
    (qExpansion 1 (normalizedCharEisensteinSeriesMFRaise ψ φ t hk hN)).coeff n =
      fourierCoeff k ψ φ t n := by
  have hpar' : ψ (-1) * φ (-1) = (-1 : ℂ) ^ ((k : ℕ) : ℤ) := by simpa using hpar
  by_cases hn : n = 0
  · subst n
    have hk' : 2 ≤ (k : ℕ) := by omega
    have hk1 : (k : ℕ) ≠ 1 := by omega
    have hi : (φ⁻¹).IsPrimitive := by
      rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
    have hg : gaussSum φ⁻¹ stdAddChar ≠ 0 := by
      intro h
      have H := gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive hi (isPrimitive_stdAddChar v)
      rw [h, zero_mul, ZMod.card] at H
      exact Nat.cast_ne_zero.mpr (NeZero.ne v) H.symm
    let s : ℂ := (-2 * π * Complex.I) ^ (k : ℕ) /
      (((k : ℕ) - 1).factorial * (v : ℂ) ^ (k : ℕ))
    have hs : s ≠ 0 := by
      exact div_ne_zero (pow_ne_zero _ (by simp [Real.pi_ne_zero]))
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne v))))
    rw [normalizedCharEisensteinSeriesMFRaise_eq_smul, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
      PowerSeries.coeff_smul, qExpansion_charEisensteinSeriesMFRaise_coeff,
      ite_eq_left (dvd_zero _), Nat.zero_div,
      qExpansion_charEisensteinSeriesMF_coeff ψ φ hk dvd_rfl hpar', ite_eq_left rfl,
      constantRow_eq_bernoulli hk' hφ, fourierCoeff_zero, constantTerm]
    simp only [hk1, false_and, ite_false, add_zero, smul_eq_mul, mul_div_assoc]
    change (2 * s * gaussSum φ⁻¹ stdAddChar)⁻¹ *
      (ψ 0 * (s * gaussSum φ⁻¹ stdAddChar * (-φ.generalizedBernoulli k / (k : ℕ)))) = _
    by_cases hu : u = 1
    · subst u
      rw [show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, ite_eq_left rfl]
      field_simp [hs, hg]
    · simp [ψ.map_zero' hu, hu]
  · simpa [fourierCoeff, hn] using
      qExpansion_normalizedCharEisensteinSeriesMFRaise_coeff ψ φ hk hN hpar' hφ hn

/-- The same formula in the natural-number arguments of TauCeti's constructor. -/
theorem qExpansion_raised_coeff_nat [NeZero u] [NeZero v] {k t : ℕ}
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (hk : 3 ≤ (k : ℤ))
    (hN : t * (u * v) ∣ N) (hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ k)
    (hφ : φ.IsPrimitive) (n : ℕ) :
    (qExpansion 1 (normalizedCharEisensteinSeriesMFRaise ψ φ t hk hN)).coeff n =
      fourierCoeff ⟨k, by omega⟩ ψ φ
        ⟨t, Nat.pos_of_dvd_of_pos (dvd_of_mul_right_dvd hN) (NeZero.pos N)⟩ n :=
  qExpansion_raised_coeff ⟨k, by omega⟩
    ⟨t, Nat.pos_of_dvd_of_pos (dvd_of_mul_right_dvd hN) (NeZero.pos N)⟩ ψ φ hk hN hpar hφ n

/-- The full expansion of the undilated TauCeti form at any admissible level. -/
theorem qExpansion_normalized_coeff [NeZero u] [NeZero v] {k : ℕ}
    (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (hk : 3 ≤ (k : ℤ))
    (hN : u * v ∣ N) (hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ k)
    (hφ : φ.IsPrimitive) (n : ℕ) :
    (qExpansion 1 (normalizedCharEisensteinSeriesMF ψ φ hk hN)).coeff n =
      fourierCoeff ⟨k, by omega⟩ ψ φ 1 n := by
  have hN' : 1 * (u * v) ∣ N := by simpa using hN
  have he : normalizedCharEisensteinSeriesMF ψ φ hk hN =
      normalizedCharEisensteinSeriesMFRaise ψ φ 1 hk hN' := by
    apply TauCeti.ModularForm.eq_of_forall_pos_qExpansion_coeff_eq one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N) (by omega)
    intro m hm
    rw [qExpansion_normalizedCharEisensteinSeriesMF_coeff ψ φ hk hN
        (by simpa using hpar) hφ hm.ne', qExpansion_raised_coeff_nat ψ φ hk hN' hpar hφ]
    simp [fourierCoeff, hm.ne']
  rw [he]
  exact qExpansion_raised_coeff ⟨k, by omega⟩ 1 ψ φ hk hN' hpar hφ n

/-- Identification as functions on the upper half-plane, including level raises.
This transports the slash law, holomorphy and all-cusp bounds to the Fourier definition. -/
theorem series_eq_raised [NeZero u] [NeZero v]
    (k t : ℕ+) (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (hk : 3 ≤ ((k : ℕ) : ℤ)) (hN : (t : ℕ) * (u * v) ∣ N)
    (hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ)) (hφ : φ.IsPrimitive) :
    series k ψ φ t hpar = ⇑(normalizedCharEisensteinSeriesMFRaise ψ φ t hk hN) := by
  ext z
  have h := ModularForm.hasSum_qExpansion (normalizedCharEisensteinSeriesMFRaise ψ φ t hk hN)
    one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) z
  simp_rw [qExpansion_raised_coeff k t ψ φ hk hN hpar hφ] at h
  exact (hasSum_series k ψ φ t hpar z).unique h

/-- The formula for the bundled index, in the parameters carried by the index itself. -/
theorem qExpansion_modularForm_coeff {k : ℕ} (a : CharIndex N k) (hk : 3 ≤ (k : ℤ)) (n : ℕ) :
    letI : NeZero a.u := NeZero.of_dvd (dvd_of_mul_right_dvd (dvd_of_mul_left_dvd a.level_dvd))
    letI : NeZero a.v := NeZero.of_dvd (dvd_of_mul_left_dvd (dvd_of_mul_left_dvd a.level_dvd))
    letI : NeZero a.t := NeZero.of_dvd (dvd_of_mul_right_dvd a.level_dvd)
    (qExpansion 1 (modularForm a hk)).coeff n =
      fourierCoeff ⟨k, by omega⟩ a.psi a.phi ⟨a.t, NeZero.pos _⟩ n := by
  let : NeZero a.u := NeZero.of_dvd (dvd_of_mul_right_dvd (dvd_of_mul_left_dvd a.level_dvd))
  let : NeZero a.v := NeZero.of_dvd (dvd_of_mul_left_dvd (dvd_of_mul_left_dvd a.level_dvd))
  let : NeZero a.t := NeZero.of_dvd (dvd_of_mul_right_dvd a.level_dvd)
  rw [modularForm, CharIndex.form_def]
  exact qExpansion_raised_coeff (N := N) ⟨k, by omega⟩ ⟨a.t, NeZero.pos _⟩
    a.psi a.phi hk a.level_dvd (by simpa using a.parity) a.phi_primitive n

/-- A bundled modular form for any nebentypus, including imprimitive characters.
It places `χ` on the complementary divisor and the modulus-one character on the divisor. -/
abbrev complementaryCharacterForm {k : ℕ} (χ : DirichletCharacter ℂ N) (hk : 3 ≤ (k : ℤ)) :=
  normalizedCharEisensteinSeriesMF (N := N) χ (1 : DirichletCharacter ℂ 1) hk
    (by simp)

theorem complementaryCharacterForm_mem {k : ℕ} (χ : DirichletCharacter ℂ N) (hk : 3 ≤ (k : ℤ)) :
    complementaryCharacterForm χ hk ∈ modFormCharSpace (k : ℤ) χ.toUnitHom := by
  simpa [complementaryCharacterForm, changeLevel_self] using
    normalizedCharEisensteinSeriesMF_mem_modFormCharSpace (N := N) χ
      (1 : DirichletCharacter ℂ 1) hk (by simp)

theorem qExpansion_complementaryCharacterForm_coeff {k : ℕ} (χ : DirichletCharacter ℂ N)
    (hk : 3 ≤ (k : ℤ)) (hχ : χ (-1) = (-1 : ℂ) ^ k) (n : ℕ) :
    (qExpansion 1 (complementaryCharacterForm χ hk)).coeff n =
      fourierCoeff ⟨k, by omega⟩ χ (1 : DirichletCharacter ℂ 1) 1 n :=
  qExpansion_normalized_coeff χ 1 hk _ (by rw [MulChar.one_apply isUnit_one.neg, mul_one, hχ])
    isPrimitive_one_level_one n

/-- Mathlib's quasimodular `E2` has constant one and coefficients `-24 σ₁(n)`. -/
theorem qExpansion_E2_coeff (n : ℕ) :
    (qExpansion 1 _root_.EisensteinSeries.E2).coeff n =
      if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℂ) := by
  let : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, Function.injective_id⟩
  symm
  refine UpperHalfPlane.qExpansion_coeff_unique (h := 1)
    (c := fun m ↦ if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ))
    _root_.EisensteinSeries.E2 one_pos
    (analyticAt_cuspFunction_zero one_pos _root_.EisensteinSeries.E2_periodic
      E2_mdifferentiable _root_.EisensteinSeries.isBoundedAtImInfty_E2) ?_ n
  intro z
  change HasSum (fun m : ℕ ↦ (if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ)) •
    Function.Periodic.qParam 1 z ^ m) (_root_.EisensteinSeries.E2 z)
  simpa [Function.Periodic.qParam, smul_eq_mul] using
    _root_.EisensteinSeries.hasSum_qExpansion_E2 (z := z)

/-- Mathlib's constant-one normalization in weight four. -/
theorem qExpansion_E₄_coeff (n : ℕ) : (qExpansion 1 ModularForm.E₄).coeff n =
    if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
  norm_num [_root_.EisensteinSeries.E_qExpansion_coeff _ ⟨2, rfl⟩,
    show bernoulli 4 = -1 / 30 by decide +kernel]

/-- Mathlib's constant-one normalization in weight six. -/
theorem qExpansion_E₆_coeff (n : ℕ) : (qExpansion 1 ModularForm.E₆).coeff n =
    if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℂ) := by
  norm_num [_root_.EisensteinSeries.E_qExpansion_coeff _ ⟨3, rfl⟩,
    show bernoulli 6 = 1 / 42 by decide +kernel]

end WeightTwoCusps.Eisenstein
