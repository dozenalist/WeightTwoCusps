module

public import Eisenstein.CuspBasis.Search.ToricReindex
public import Eisenstein.CuspBasis.Search.ToricHeckeReduction
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Killing the first correction in the toric coefficient formula

Subtracting the boundary symbol `(x,y) ↦ R(x,0) - R(y,0)` preserves all
Manin relations used in the reindexing. Its Hecke sum telescopes to a single
weighted divisor sum. The normalized symbol has zero first correction, so no
derivative identity is needed.
-/

public section
open Finset
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The sum of differences at the bottom entries of the reduced matrices is
an ordinary divisor sum. This includes the matrices on both axes. -/
theorem sum_reducedHeckeMatrices_boundary (n : ℕ) (f : ℕ → ℂ) (zero : f 0 = 0) :
    (∑ p ∈ reducedHeckeMatrices n, (f p.2.2.2 - f p.2.2.1)) =
      ∑ d ∈ n.divisors, (d : ℂ) * f d := by
  have telescope := sum_reducedHeckeMatrices_telescope n
    (fun _ _ c _ => f c) (fun _ b _ d => if b = 0 then 0 else f d)
    (by intros; simp) (by intro a b c d q h hb _ _; simp [hb.ne'])
  have endSum : (∑ p ∈ reducedHeckeMatrices n with p.2.2.1 = 0, f p.2.2.1) = 0 := by
    apply sum_eq_zero
    intro p hp
    rw [show p.2.2.1 = 0 from (mem_filter.mp hp).2, zero]
  rw [endSum, sum_sub_distrib, sub_eq_zero] at telescope
  rw [sum_sub_distrib, telescope, ← sum_sub_distrib]
  have eq (d : ℕ) : (d : ℂ) * f d = ∑ _ ∈ range d, f d := by simp
  simp_rw [eq]
  rw [sum_sigma']
  have rewrite (p : ℕ × ℕ × ℕ × ℕ) :
      f p.2.2.2 - (if p.2.1 = 0 then 0 else f p.2.2.2) =
        if p.2.1 = 0 then f p.2.2.2 else 0 := by split <;> simp
  simp_rw [rewrite]
  rw [← sum_filter]
  apply sum_nbij' (fun (_, _, c, d) => ⟨d, c⟩) (fun p => (n / p.1, 0, p.2, p.1))
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨ha, hc, e⟩, rfl⟩ := h
    simp only [zero_mul, add_zero] at e
    subst n
    have hd : 0 < d := by omega
    simp [mem_sigma, Nat.mem_divisors, hd.ne', ha.ne', hc]
  · rintro ⟨d, c⟩ h
    simp only [mem_sigma, mem_range] at h
    have dvd := Nat.dvd_of_mem_divisors h.1
    have hn := Nat.pos_of_mem_divisors h.1
    have pos := (Nat.ne_zero_of_mem_divisors h.1).bot_lt
    exact mem_filter.mpr ⟨mem_reducedHeckeMatrices.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd pos dvd) hn, h.2, by simpa using Nat.div_mul_cancel dvd⟩, rfl⟩
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨ha, hc, e⟩, rfl⟩ := h
    simp only [zero_mul, add_zero] at e
    subst n
    simp [Nat.mul_div_cancel _ (show 0 < d by omega)]
  · rintro ⟨d, c⟩ _
    rfl
  · rintro ⟨a, b, c, d⟩ _
    rfl

variable {N : ℕ} (K : ℕ) (R : ℤ → ℤ → ℂ) (c : ℕ → ZMod N → ZMod N → ℂ)
  (hR : ∀ m n : ℤ, R m n = ∑ j ∈ range (K + 1), c j m n * (m : ℂ) ^ (K - j) * (n : ℂ) ^ j)

include hR in
theorem toricSymbol_at_zero (m : ℤ) : R m 0 = c 0 m 0 * (m : ℂ) ^ K := by
  rw [hR, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos K))]
  · simp
  · intro j _ hj
    simp [zero_pow hj]

include hR in
theorem toricSymbol_sub_boundary :
    ∃ c' : ℕ → ZMod N → ZMod N → ℂ, ∀ m n : ℤ,
      R m n - R m 0 + R n 0 =
        ∑ j ∈ range (K + 1), c' j m n * (m : ℂ) ^ (K - j) * (n : ℂ) ^ j := by
  refine ⟨fun j x y => c j x y - (if j = 0 then c 0 x 0 else 0) +
    (if j = K then c 0 y 0 else 0), fun m n => ?_⟩
  rw [toricSymbol_at_zero K R c hR, toricSymbol_at_zero K R c hR, hR]
  simp only [add_mul, sub_mul, ite_mul, zero_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq']
  simp

/-- Reindexed coefficient identity with the first correction eliminated. -/
theorem normalized_toricPartitions_sum (R : ℤ → ℤ → ℂ)
    (swap : ∀ x y, R x y = -R y x) (even : ∀ x y, R x (-y) = R x y)
    (triangle : ∀ x y, R x (x + y) = R x y + R y (x + y)) (n : ℕ) :
    let T (x y : ℤ) := R x y - R x 0 + R y 0
    (∑ p ∈ toricPartitions n,
      (T p.2.2.1 ((p.2.2.1 : ℤ) + p.2.2.2) - T p.2.2.1 ((p.2.2.1 : ℤ) - p.2.2.2))) =
    3 * ((∑ p ∈ reducedHeckeMatrices n, R p.2.2.1 p.2.2.2) +
      ∑ d ∈ n.divisors, (d : ℂ) * R d 0) +
      ∑ d ∈ n.divisors, (T d 0 + 2 * ∑ e ∈ Ico 1 d, T d e) := by
  intro T
  have zero : R 0 0 = 0 := by linear_combination (norm := ring) (swap 0 0) / 2
  have flip (x : ℤ) : R (-x) 0 = R x 0 := by rw [swap (-x), even, ← swap]
  rw [toricPartitions_sum n T
    (fun x y => by unfold T; rw [swap x y]; ring)
    (fun x y => by unfold T; rw [even, flip])
    (fun x y => by unfold T; rw [triangle]; ring)]
  have hT (x : ℤ) : T x 0 = 0 := by simp [T, zero]
  simp only [hT, mul_zero, sum_const_zero, add_zero]
  rw [← sum_reducedHeckeMatrices_boundary n (fun a => R a 0) (by simpa using zero),
    ← sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro p _
  unfold T
  ring

end WeightTwoCusps.Eisenstein.CuspBasis.Search
