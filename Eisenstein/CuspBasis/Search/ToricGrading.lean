module

public import Eisenstein.CuspBasis.Search.ToricWeightTwo
public import Dimension.Gamma_0.Index
import Eisenstein.CuspProduct.Corrected
import Mathlib.Algebra.Polynomial.Roots

/-!
# Extracting the modular part of a toric expression

The matrix with rows `(1,t)` and `(c,1+ct)`, where `c` is a positive multiple
of the level, acts by polynomials in `u = cz + 1 + ct` and `c`. First interpolate
in `u`, then in `c`. Substituting the value of `c` that kills the uncorrected
weight-two generator gives a well-defined polynomial in `u`. On modular forms
of weight `w` this polynomial is the original value times `u^w`.
-/

public noncomputable section
open UpperHalfPlane CongruenceSubgroup Polynomial
open scoped MatrixGroups ModularForm
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N : ℕ} [NeZero N]

private def shear (N m t : ℕ) : SL(2, ℤ) :=
  CongruenceIndex.mkSL 1 t (N * (m + 1)) (1 + N * (m + 1) * t) (by ring)

private theorem shear_mem (N m t : ℕ) : shear N m t ∈ Gamma1 N := by
  apply (Gamma1_mem N _).2
  simp [shear, CongruenceIndex.mkSL]

private theorem shear_denom (N m t : ℕ) (z : ℍ) :
    denom (shear N m t) z = (N : ℂ) * (m + 1) * z + (1 + N * (m + 1) * t) := by
  change ((((N : ℤ) * (m + 1) : ℤ) : ℝ) : ℂ) * z +
    (((1 + (N : ℤ) * (m + 1) * t : ℤ) : ℝ) : ℂ) = _
  push_cast
  rfl

private theorem denom_injective (m : ℕ) (z : ℍ) :
    Function.Injective (fun t : ℕ => denom (shear N m t) z) := by
  intro x y h
  simp only [shear_denom, add_right_inj] at h
  have nz : (N : ℂ) * (m + 1) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (NeZero.pos N) (Nat.succ_pos m)).ne'
  exact_mod_cast mul_left_cancel₀ nz h

/-- The exceptional progression has positive coefficients twice those of
`N E₂(Nz)` in first-coefficient normalization. -/
def exceptionalToric (N : ℕ) [NeZero N] (z : ℍ) : ℂ :=
  (N : ℂ) * rawWeightTwoDilate ⟨N, NeZero.pos N⟩ z

private def defect : ℂ :=
  (1 / 24) * (1 / (2 * riemannZeta 2)) * (2 * Real.pi * Complex.I)

private theorem defect_ne : defect ≠ 0 := by
  have hz : riemannZeta (2 : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold defect
  exact mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero one_ne_zero
    (mul_ne_zero (by norm_num) hz))) (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)

omit [NeZero N] in
private theorem modular_shear {w : ℕ} (F : ModularForm (Gamma1 N) w) (z : ℍ) (m t : ℕ) :
    F (shear N m t • z) = F z * denom (shear N m t) z ^ w := by
  let γ := shear N m t
  have slash : (F : ℍ → ℂ) ∣[(w : ℤ)] γ = F := by
    rw [ModularForm.SL_slash, TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    exact F.slash_action_eq' _ ⟨γ, shear_mem .., rfl⟩
  have h := congrFun slash z
  rw [ModularForm.SL_slash_apply, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at h
  exact (div_eq_iff (pow_ne_zero _ (denom_ne_zero _ _))).mp h

private theorem exceptional_shear (z : ℍ) (m t : ℕ) :
    exceptionalToric N (shear N m t • z) =
      exceptionalToric N z * denom (shear N m t) z ^ 2 +
        defect * (N * (m + 1)) * denom (shear N m t) z := by
  let γ := shear N m t
  let d : ℕ+ := ⟨N, NeZero.pos N⟩
  let G : ModularForm (Gamma1 N) ((2 : ℕ) : ℤ) :=
    (-1 / 24 : ℂ) • correctedE2AtGamma1 N N (dvd_refl _)
  have diff (w : ℍ) : exceptionalToric N w =
      (-1 / 24 : ℂ) * _root_.EisensteinSeries.E2 w - G w := by
    have h := series_two_sub_dilate d w
    rw [series_two_trivial] at h
    simp only [G, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change _ = _ - (-1 / 24 : ℂ) * TauCeti.EisensteinSeries.correctedE2 (d : ℕ) w
    rw [← h, sub_sub_cancel]
    rfl
  have he := congrFun (_root_.EisensteinSeries.E2_slash_action γ) z
  simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    _root_.EisensteinSeries.D2, zpow_neg, zpow_ofNat, ← div_eq_mul_inv] at he
  have row : ((γ 1 0 : ℤ) : ℂ) = N * (m + 1) := by simp [γ, shear, CongruenceIndex.mkSL]
  rw [row] at he
  rw [diff, diff, modular_shear]
  dsimp only [defect]
  have nz := denom_ne_zero γ z
  change (-1 / 24 : ℂ) * _root_.EisensteinSeries.E2 (γ • z) - G z * denom γ z ^ 2 = _
  field_simp at he
  unfold γ at *
  linear_combination (norm := ring) -he / 24

/-- The polynomial obtained by interpolating the transformation of a function
on the indicated family of matrices and eliminating the weight-two defect. -/
def ToricGrade (N : ℕ) [NeZero N] (f : ℍ → ℂ) (P : ℍ → ℂ[X]) : Prop :=
  ∀ (z : ℍ) (u : ℂ), ∃ Q : ℂ[X],
    Q.eval (-u * exceptionalToric N z / defect) = (P z).eval u ∧
      ∀ m : ℕ, ∃ A : ℂ[X], A.eval u = Q.eval ((N : ℂ) * (m + 1)) ∧
        ∀ t : ℕ, A.eval (denom (shear N m t) z) = f (shear N m t • z)

namespace ToricGrade

variable {f g : ℍ → ℂ} {P Q : ℍ → ℂ[X]}

theorem unique (h : ToricGrade N f P) (h' : ToricGrade N f Q) : P = Q := by
  funext z
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_univ.mono fun u _ => ?_
  obtain ⟨p, hp, ep⟩ := h z u
  obtain ⟨q, hq, eq⟩ := h' z u
  have inj : Function.Injective (fun m : ℕ => (N : ℂ) * (m + 1)) := by
    intro a b hab
    exact_mod_cast add_right_cancel (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)) hab)
  have pq : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha, ea⟩ := ep m
    obtain ⟨b, hb, eb⟩ := eq m
    have ab : a = b := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective (denom_injective (N := N) m z)).mono
      rintro _ ⟨t, rfl⟩
      exact (ea t).trans (eb t).symm
    exact ha.symm.trans (ab ▸ hb)
  exact hp.symm.trans (pq ▸ hq)

theorem add (hf : ToricGrade N f P) (hg : ToricGrade N g Q) :
    ToricGrade N (f + g) (P + Q) := by
  intro z u
  obtain ⟨p, hp, ep⟩ := hf z u
  obtain ⟨q, hq, eq⟩ := hg z u
  refine ⟨p + q, by simp only [eval_add, hp, hq, Pi.add_apply], fun m => ?_⟩
  obtain ⟨a, ha, ea⟩ := ep m
  obtain ⟨b, hb, eb⟩ := eq m
  exact ⟨a + b, by simp [ha, hb], fun t => by simp [ea, eb]⟩

theorem mul (hf : ToricGrade N f P) (hg : ToricGrade N g Q) :
    ToricGrade N (f * g) (P * Q) := by
  intro z u
  obtain ⟨p, hp, ep⟩ := hf z u
  obtain ⟨q, hq, eq⟩ := hg z u
  refine ⟨p * q, by simp only [eval_mul, hp, hq, Pi.mul_apply], fun m => ?_⟩
  obtain ⟨a, ha, ea⟩ := ep m
  obtain ⟨b, hb, eb⟩ := eq m
  exact ⟨a * b, by simp [ha, hb], fun t => by simp [ea, eb]⟩

theorem const (N : ℕ) [NeZero N] (b : ℂ) :
    ToricGrade N (fun _ => b) (fun _ => C b) :=
  fun _ _ => ⟨C b, by simp, fun m => ⟨C b, by simp, fun _ => by simp⟩⟩

theorem smul (hf : ToricGrade N f P) (b : ℂ) :
    ToricGrade N (b • f) (b • P) := by
  convert (const N b).mul hf using 1
  funext z
  simp [smul_eq_C_mul]

theorem modular {w : ℕ} (F : ModularForm (Gamma1 N) w) :
    ToricGrade N F (fun z => C (F z) * X ^ w) := by
  intro z u
  refine ⟨C (F z * u ^ w), by simp, fun m => ⟨C (F z) * X ^ w, by simp, fun t => ?_⟩⟩
  rw [modular_shear]; simp

theorem exceptional : ToricGrade N (exceptionalToric N) 0 := by
  intro z u
  refine ⟨C (exceptionalToric N z * u ^ 2) + C (defect * u) * X, ?_, fun m => ?_⟩
  · simp
    field_simp [defect_ne]
    ring
  · refine ⟨C (exceptionalToric N z) * X ^ 2 + C (defect * (N * (m + 1))) * X,
      by simp; ring, fun t => ?_⟩
    rw [exceptional_shear]; simp

end ToricGrade
end WeightTwoCusps.Eisenstein.CuspBasis.Search
