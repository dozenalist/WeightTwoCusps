module

public import Eisenstein.CuspBasis.Search.ToricHecke
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reindexing the toric product coefficients

Proposition 5.6 of Borisov and Gunnells, [Toric modular forms of higher
weight](https://arxiv.org/abs/math/0203242). The four summation variables
are stored as the two multiplicities followed by the two divisors.
-/

public section

open Finset
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Positive solutions of the convolution equation for two divisor sums. -/
def toricPartitions (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let s := range (n + 1)
  (s ×ˢ s ×ˢ s ×ˢ s).filter fun (m, l, x, y) =>
    0 < m ∧ 0 < l ∧ 0 < x ∧ 0 < y ∧ m * x + l * y = n

@[simp]
theorem mem_toricPartitions {n m l x y : ℕ} :
    (m, l, x, y) ∈ toricPartitions n ↔
      0 < m ∧ 0 < l ∧ 0 < x ∧ 0 < y ∧ m * x + l * y = n := by
  simp only [toricPartitions, mem_filter, mem_product, mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨hm, hl, hx, hy, rfl⟩ := h
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

variable (n : ℕ) (R : ℤ → ℤ → ℂ)

private theorem leftSum :
    (∑ p ∈ toricPartitions n with p.1 ≤ p.2.1,
      R p.2.2.1 ((p.2.2.1 : ℤ) + p.2.2.2)) =
    ∑ p ∈ reducedHeckeMatrices n with 0 < p.2.2.1, R p.2.2.1 p.2.2.2 := by
  apply sum_nbij' (fun (m, l, x, y) => (l, l - m, x, x + y))
    (fun (a, b, c, d) => (a - b, a, c, d - c))
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    obtain ⟨⟨hm, hl, hx, hy, rfl⟩, hml⟩ := h
    refine mem_filter.mpr ⟨mem_reducedHeckeMatrices.mpr ⟨by omega, by omega, ?_⟩, hx⟩
    nlinarith [congrArg (· * x) (Nat.sub_add_cancel hml)]
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨ha, hd, eq⟩, hc⟩ := h
    refine mem_filter.mpr ⟨mem_toricPartitions.mpr ⟨by omega, by omega, hc, by omega, ?_⟩,
      Nat.sub_le ..⟩
    nlinarith [congrArg (· * c) (Nat.sub_add_cancel ha.le),
      congrArg (a * ·) (Nat.sub_add_cancel hd.le)]
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    simp [Nat.sub_sub_self h.2]
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    simp [Nat.sub_sub_self h.1.1.le, Nat.add_sub_of_le h.1.2.1.le]
  · rintro ⟨m, l, x, y⟩ _
    simp

private theorem rightSum :
    (∑ p ∈ toricPartitions n with p.2.1 < p.1,
      R p.2.2.2 ((p.2.2.1 : ℤ) + p.2.2.2)) =
    ∑ p ∈ reducedHeckeMatrices n with 0 < p.2.1 ∧ 0 < p.2.2.1, R p.2.2.1 p.2.2.2 := by
  apply sum_nbij' (fun (m, l, x, y) => (m, m - l, y, x + y))
    (fun (a, b, c, d) => (a, a - b, d - c, c))
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    obtain ⟨⟨hm, hl, hx, hy, rfl⟩, hlm⟩ := h
    refine mem_filter.mpr ⟨mem_reducedHeckeMatrices.mpr ⟨by omega, by omega, ?_⟩,
      Nat.sub_pos_of_lt hlm, hy⟩
    nlinarith [congrArg (· * y) (Nat.sub_add_cancel hlm.le)]
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨ha, hd, eq⟩, hb, hc⟩ := h
    refine mem_filter.mpr ⟨mem_toricPartitions.mpr ⟨by omega, by omega, by omega, hc, ?_⟩,
      Nat.sub_lt (by omega) hb⟩
    nlinarith [congrArg (· * c) (Nat.sub_add_cancel ha.le),
      congrArg (a * ·) (Nat.sub_add_cancel hd.le)]
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    simp [Nat.sub_sub_self h.2.le]
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    simp [Nat.sub_sub_self h.1.1.le, Nat.sub_add_cancel h.1.2.1.le]
  · rintro ⟨m, l, x, y⟩ _
    simp

private theorem lowerSum (swap : ∀ x y, R x y = -R y x) :
    (∑ p ∈ toricPartitions n with p.2.2.2 ≤ p.2.2.1,
      R p.2.2.1 ((p.2.2.1 : ℤ) - p.2.2.2)) =
    -∑ p ∈ reducedHeckeMatrices n with 0 < p.2.1, R p.2.2.1 p.2.2.2 := by
  rw [← sum_neg_distrib]
  apply sum_nbij' (fun (m, l, x, y) => (m + l, l, x - y, x))
    (fun (a, b, c, d) => (a - b, b, d, d - c))
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    obtain ⟨⟨hm, hl, hx, hy, rfl⟩, hyx⟩ := h
    refine mem_filter.mpr ⟨mem_reducedHeckeMatrices.mpr ⟨by omega, by omega, ?_⟩, hl⟩
    nlinarith [congrArg (l * ·) (Nat.sub_add_cancel hyx)]
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨ha, hd, eq⟩, hb⟩ := h
    refine mem_filter.mpr ⟨mem_toricPartitions.mpr ⟨by omega, hb, by omega, by omega, ?_⟩,
      Nat.sub_le ..⟩
    nlinarith [congrArg (· * d) (Nat.sub_add_cancel ha.le),
      congrArg (b * ·) (Nat.sub_add_cancel hd.le)]
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    simp [Nat.sub_sub_self h.2]
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    simp [Nat.sub_add_cancel h.1.1.le, Nat.sub_sub_self h.1.2.1.le]
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    simp only [Nat.cast_sub h.2]
    exact swap _ _

private theorem upperSum (even : ∀ x y, R x (-y) = R x y) :
    (∑ p ∈ toricPartitions n with p.2.2.1 < p.2.2.2,
      R p.2.2.1 ((p.2.2.1 : ℤ) - p.2.2.2)) =
    ∑ p ∈ toricPartitions n with p.2.1 < p.1, R p.2.2.1 p.2.2.2 := by
  apply sum_nbij' (fun (m, l, x, y) => (m + l, l, x, y - x))
    (fun (m, l, x, y) => (m - l, l, x, x + y))
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    obtain ⟨⟨hm, hl, hx, hy, rfl⟩, hxy⟩ := h
    refine mem_filter.mpr ⟨mem_toricPartitions.mpr ⟨by omega, hl, hx, by omega, ?_⟩,
      Nat.lt_add_of_pos_left hm⟩
    nlinarith [congrArg (l * ·) (Nat.sub_add_cancel hxy.le)]
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    obtain ⟨⟨hm, hl, hx, hy, rfl⟩, hlm⟩ := h
    refine mem_filter.mpr ⟨mem_toricPartitions.mpr ⟨by omega, hl, hx, by omega, ?_⟩,
      Nat.lt_add_of_pos_right hy⟩
    nlinarith [congrArg (· * x) (Nat.sub_add_cancel hlm.le)]
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    simp [Nat.add_sub_of_le h.2.le]
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    simp [Nat.sub_add_cancel h.2.le]
  · rintro ⟨m, l, x, y⟩ h
    simp only [mem_filter, mem_toricPartitions] at h
    simp only [Nat.cast_sub h.2.le]
    rw [← even _ ((y : ℤ) - x), neg_sub]

private theorem horizontalBoundary :
    (∑ p ∈ reducedHeckeMatrices n with p.2.2.1 = 0, 2 * R p.2.2.2 0) =
    ∑ d ∈ n.divisors, 2 * (n : ℂ) / d * R d 0 := by
  have expand (d : ℕ) (hd : d ∈ n.divisors) :
      2 * (n : ℂ) / d * R d 0 = ∑ _ ∈ range (n / d), 2 * R d 0 := by
    have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have eq : ((n / d : ℕ) : ℂ) * d = n := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring_nf
    grind
  rw [sum_congr rfl expand, sum_sigma']
  apply sum_nbij' (fun (_, b, _, d) => ⟨d, b⟩) (fun p => (n / p.1, p.2, 0, p.1))
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨hb, hd, eq⟩, rfl⟩ := h
    simp only [mul_zero, add_zero] at eq
    subst n
    have ha : 0 < a := by omega
    simp [mem_sigma, Nat.mem_divisors, hd.ne', ha.ne', Nat.mul_div_cancel _ hd, hb]
  · rintro ⟨d, b⟩ h
    simp only [mem_sigma, mem_range] at h
    exact mem_filter.mpr ⟨mem_reducedHeckeMatrices.mpr ⟨h.2, Nat.pos_of_mem_divisors h.1,
      by simpa using Nat.div_mul_cancel (Nat.dvd_of_mem_divisors h.1)⟩, rfl⟩
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨hb, hd, eq⟩, rfl⟩ := h
    simp only [mul_zero, add_zero] at eq
    subst n
    simp [Nat.mul_div_cancel _ hd]
  · rintro ⟨d, b⟩ _
    rfl
  · rintro ⟨a, b, c, d⟩ _
    rfl

private theorem verticalBoundary :
    (∑ p ∈ reducedHeckeMatrices n with p.2.1 = 0,
      (if p.2.2.1 = 0 then 1 else 2 : ℂ) * R p.2.2.2 p.2.2.1) =
    ∑ d ∈ n.divisors, (R d 0 + 2 * ∑ c ∈ Ico 1 d, R d c) := by
  have expand (d : ℕ) (hd : d ∈ n.divisors) :
      R d 0 + 2 * ∑ c ∈ Ico 1 d, R d c =
        ∑ c ∈ range d, (if c = 0 then 1 else 2 : ℂ) * R d c := by
    have eq : range d = insert 0 (Ico 1 d) := by
      have := Nat.pos_of_mem_divisors hd
      ext i
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    rw [eq, sum_insert (by simp), mul_sum]
    simp only [ite_true, one_mul, Nat.cast_zero]
    congr 1
    exact sum_congr rfl fun c hc => by rw [ite_eq_right (Nat.ne_of_gt (mem_Ico.mp hc).1)]
  rw [sum_congr rfl expand, sum_sigma']
  apply sum_nbij' (fun (_, _, c, d) => ⟨d, c⟩) (fun p => (n / p.1, 0, p.2, p.1))
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨ha, hc, eq⟩, rfl⟩ := h
    simp only [zero_mul, add_zero] at eq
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
    obtain ⟨⟨ha, hc, eq⟩, rfl⟩ := h
    simp only [zero_mul, add_zero] at eq
    subst n
    simp [Nat.mul_div_cancel _ (show 0 < d by omega)]
  · rintro ⟨d, c⟩ _
    rfl
  · rintro ⟨a, b, c, d⟩ _
    rfl

/-- The finite identity of Proposition 5.6. The symmetrized symbol vanishes
on inadmissible rows, so the determinant need not be coprime to the level. -/
theorem toricPartitions_sum (swap : ∀ x y, R x y = -R y x)
    (even : ∀ x y, R x (-y) = R x y)
    (triangle : ∀ x y, R x (x + y) = R x y + R y (x + y)) :
    (∑ p ∈ toricPartitions n,
      (R p.2.2.1 ((p.2.2.1 : ℤ) + p.2.2.2) - R p.2.2.1 ((p.2.2.1 : ℤ) - p.2.2.2))) =
    3 * (∑ p ∈ reducedHeckeMatrices n, R p.2.2.1 p.2.2.2) +
      (∑ d ∈ n.divisors, 2 * (n : ℂ) / d * R d 0) +
      ∑ d ∈ n.divisors, (R d 0 + 2 * ∑ c ∈ Ico 1 d, R d c) := by
  rw [sum_sub_distrib,
    ← sum_filter_add_sum_filter_not (toricPartitions n) (fun p => p.1 ≤ p.2.1)
      (fun p => R p.2.2.1 ((p.2.2.1 : ℤ) + p.2.2.2)),
    ← sum_filter_add_sum_filter_not (toricPartitions n) (fun p => p.2.2.2 ≤ p.2.2.1)
      (fun p => R p.2.2.1 ((p.2.2.1 : ℤ) - p.2.2.2))]
  simp only [not_le]
  rw [leftSum, lowerSum n R swap, upperSum n R even]
  conv_lhs =>
    lhs
    rhs
    arg 2
    ext p
    rw [triangle]
  rw [sum_add_distrib, rightSum, ← horizontalBoundary, ← verticalBoundary]
  rw [show ∀ a b c d : ℂ, a + (b + c) - (-d + b) = a + c + d from
    fun a b c d => by ring]
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a, b, c, d⟩ _
  rw [swap (d : ℤ) 0, swap (d : ℤ) (c : ℤ)]
  simp only [Nat.pos_iff_ne_zero, ne_eq]
  split_ifs <;> first | omega | ring1 | subst c; rw [Nat.cast_zero]; ring1

end WeightTwoCusps.Eisenstein.CuspBasis.Search
