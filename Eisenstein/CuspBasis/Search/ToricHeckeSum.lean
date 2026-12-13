module

public import Eisenstein.CuspBasis.Search.ToricConvolution
public import Eisenstein.CuspBasis.Search.ToricNormalization
import Mathlib.Tactic.LinearCombination

/-! # The toric expansion of the Hecke sum

The boundary normalization in Proposition 5.6 of Borisov–Gunnells replaces
the derivative term by a single signed series of the original weight.
-/

public noncomputable section
open Finset
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Positive Fourier coefficients of the Hecke sum lie in any space containing
the toric series through weight `K + 2` and products in that weight. -/
theorem toricHeckeSum_mem {N : ℕ} [NeZero N] (K : ℕ) (R : ℤ → ℤ → ℂ)
    (c : ℕ → ZMod N → ZMod N → ℂ)
    (hR : ∀ m n : ℤ, R m n = ∑ j ∈ range (K + 1),
      c j m n * (m : ℂ) ^ (K - j) * (n : ℂ) ^ j)
    (swap : ∀ x y, R x y = -R y x) (even : ∀ x y, R x (-y) = R x y)
    (triangle : ∀ x y, R x (x + y) = R x y + R y (x + y))
    (S : Submodule ℂ (ℕ+ → ℂ))
    (single : ∀ w : ℕ+, (w : ℕ) ≤ K + 2 → ∀ a : ZMod N,
      (fun n : ℕ+ => (toricSeries w a).coeff n) ∈ S)
    (product : ∀ w v : ℕ+, (w : ℕ) + (v : ℕ) = K + 2 → ∀ a b : ZMod N,
      (fun n : ℕ+ => (toricSeries w a * toricSeries v b).coeff n) ∈ S) :
    (fun n : ℕ+ => ∑ p ∈ reducedHeckeMatrices n, R p.2.2.1 p.2.2.2) ∈ S := by
  have flip (x y : ℤ) : R (-x) y = R x y := by rw [swap (-x), even, ← swap]
  let T (x y : ℤ) := R x y - R x 0 + R y 0
  have symm (x y : ℤ) : T (-x) (-y) = T x y := by simp only [T, flip, even]
  have diag (x : ℤ) : T x x = 0 := by
    unfold T
    linear_combination (swap x x) / 2
  obtain ⟨b, hb⟩ := toricSymbol_sub_boundary K R c hR
  have conv := toricConvolution K T b hb symm S product
  have corr := toricCorrection₂ K T b hb symm diag S fun w hw a => by
    simpa only [toricSeries_coeff] using single w hw a
  have boundary : (fun n : ℕ+ => ∑ d ∈ (n : ℕ).divisors, (d : ℂ) * R d 0) ∈ S := by
    convert S.smul_mem ((2 : ℂ)⁻¹) (S.sum_mem (t := univ) fun a _ =>
      S.smul_mem (c 0 a 0) (single ⟨K + 2, by omega⟩ le_rfl a)) using 1
    funext n
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    simp_rw [toricSeries_coeff ⟨K + 2, by omega⟩]
    refine Eq.trans ?_ (congrArg ((2 : ℂ)⁻¹ * ·)
      (signed_progressionCoeff (K + 1) (fun a => c 0 a 0) n).symm)
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    have hd := flip d 0
    simp only [toricSymbol_at_zero K R c hR, Int.cast_natCast, Int.cast_neg] at hd ⊢
    rw [pow_succ, pow_succ]
    linear_combination -(d : ℂ) * hd / 2
  convert S.sub_mem (S.smul_mem ((3 : ℂ)⁻¹) (S.sub_mem conv corr)) boundary using 1
  funext n
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [normalized_toricPartitions_sum R swap even triangle]
  ring

end WeightTwoCusps.Eisenstein.CuspBasis.Search
