module

public import Eisenstein.CuspBasis.Search.ToricHecke
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! # Telescoping the reduced Hecke matrices

For a matrix `M = !![a,b;c,d]` with `b > 0`, the next matrix in its unimodular
chain is `M !![0,-1;1,q]` with `q = ⌈a / b⌉`. It has first column equal to the
second column of `M`. Every matrix with `c > 0` occurs exactly once in this way.
-/

public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search
open Finset

private theorem ceil_bounds {a b : ℕ} (hb : 0 < b) (h : b < a) :
    let q := (a + b - 1) / b
    2 ≤ q ∧ a ≤ q * b ∧ q * b < a + b := by
  intro q
  have eq := Nat.div_add_mod (a + b - 1) b
  have lt := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at eq
  change q * b + _ = _ at eq
  refine ⟨(Nat.le_div_iff_mul_le hb).mpr (by omega), by omega, by omega⟩

private theorem next_matrix {n a b c d : ℕ} (h : (a, b, c, d) ∈ reducedHeckeMatrices n)
    (hb : 0 < b) :
    let q := (a + b - 1) / b
    (b, q * b - a, d, q * d - c) ∈ reducedHeckeMatrices n ∧ 0 < d ∧
      (q * d - c + d - 1) / d = q ∧ q * b - (q * b - a) = a ∧ q * d - (q * d - c) = c := by
  intro q
  obtain ⟨ba, cd, det⟩ := mem_reducedHeckeMatrices.mp h
  obtain ⟨two, low, high⟩ := ceil_bounds hb ba
  change 2 ≤ q at two
  have big : d + c < q * d := by nlinarith
  change a ≤ q * b at low
  change q * b < a + b at high
  refine ⟨mem_reducedHeckeMatrices.mpr ⟨by omega, by omega, ?_⟩, by omega,
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega), by omega, by omega⟩
  have h₁ : (q * b - a) + a = q * b := Nat.sub_add_cancel low
  have h₂ : (q * d - c) + c = q * d := Nat.sub_add_cancel (by omega)
  nlinarith [congrArg (· * d) h₁, congrArg (b * ·) h₂]

private theorem reflect_mem {n a b c d : ℕ} :
    (d, c, b, a) ∈ reducedHeckeMatrices n ↔ (a, b, c, d) ∈ reducedHeckeMatrices n := by
  simp only [mem_reducedHeckeMatrices, Nat.mul_comm d a, Nat.mul_comm c b]
  tauto

/-- Cancel all interior vertices of the continued-fraction chains. Only the upper
triangular matrices remain. The hypotheses are the endpoint and gluing relations. -/
theorem sum_reducedHeckeMatrices_telescope {A : Type*} [AddCommGroup A] (n : ℕ)
    (F G : ℕ → ℕ → ℕ → ℕ → A)
    (endpoint : ∀ a c d, (a, 0, c, d) ∈ reducedHeckeMatrices n → G a 0 c d = 0)
    (glue : ∀ a b c d q, (a, b, c, d) ∈ reducedHeckeMatrices n → 0 < b →
      a ≤ q * b → q * b < a + b → G a b c d = F b (q * b - a) d (q * d - c)) :
    (∑ x ∈ reducedHeckeMatrices n,
      (F x.1 x.2.1 x.2.2.1 x.2.2.2 - G x.1 x.2.1 x.2.2.1 x.2.2.2)) =
    ∑ x ∈ (reducedHeckeMatrices n).filter (fun x => x.2.2.1 = 0), F x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  let s := reducedHeckeMatrices n
  let f (x : ℕ × ℕ × ℕ × ℕ) := F x.1 x.2.1 x.2.2.1 x.2.2.2
  let g (x : ℕ × ℕ × ℕ × ℕ) := G x.1 x.2.1 x.2.2.1 x.2.2.2
  have matchSum : ∑ x ∈ s.filter (fun x => x.2.1 ≠ 0), g x =
      ∑ x ∈ s.filter (fun x => x.2.2.1 ≠ 0), f x := by
    refine sum_bij'
      (fun (a, b, c, d) _ =>
        let q := (a + b - 1) / b
        (b, q * b - a, d, q * d - c))
      (fun (a, b, c, d) _ =>
        let q := (d + c - 1) / c
        (q * a - b, a, q * c - d, c)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ h
      obtain ⟨h, hb⟩ := mem_filter.mp h
      obtain ⟨mem, pos, _⟩ := next_matrix h (Nat.pos_of_ne_zero hb)
      exact mem_filter.mpr ⟨mem, pos.ne'⟩
    · rintro ⟨a, b, c, d⟩ h
      obtain ⟨h, hc⟩ := mem_filter.mp h
      obtain ⟨mem, pos, _⟩ := next_matrix (reflect_mem.mpr h) (Nat.pos_of_ne_zero hc)
      exact mem_filter.mpr ⟨reflect_mem.mp mem, pos.ne'⟩
    · rintro ⟨a, b, c, d⟩ h
      obtain ⟨h, hb⟩ := mem_filter.mp h
      obtain ⟨_, _, rev, ha, hc⟩ := next_matrix h (Nat.pos_of_ne_zero hb)
      simp only [rev, ha, hc]
    · rintro ⟨a, b, c, d⟩ h
      obtain ⟨h, hc⟩ := mem_filter.mp h
      obtain ⟨_, _, rev, hd, hb⟩ := next_matrix (reflect_mem.mpr h) (Nat.pos_of_ne_zero hc)
      simp only [rev, hd, hb]
    · rintro ⟨a, b, c, d⟩ h
      obtain ⟨h, hb⟩ := mem_filter.mp h
      obtain ⟨_, low, high⟩ := ceil_bounds (Nat.pos_of_ne_zero hb)
        (mem_reducedHeckeMatrices.mp h).1
      exact glue a b c d _ h (Nat.pos_of_ne_zero hb) low high
  have zero : ∑ x ∈ s.filter (fun x => x.2.1 = 0), g x = 0 := by
    apply sum_eq_zero
    rintro ⟨a, b, c, d⟩ h
    obtain ⟨h, hb⟩ := mem_filter.mp h
    change b = 0 at hb
    subst b
    exact endpoint a c d h
  change (∑ x ∈ s, (f x - g x)) = _
  rw [sum_sub_distrib, ← sum_filter_add_sum_filter_not s (fun x => x.2.1 = 0) g,
    zero, zero_add, matchSum, ← sum_filter_add_sum_filter_not s (fun x => x.2.2.1 = 0) f,
    add_sub_cancel_right]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
