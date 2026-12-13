module

public import Eisenstein.CuspBasis.Search.ToricHeckeRelations
public import Eisenstein.CuspBasis.Search.ToricHeckeReduction
import all Eisenstein.CuspBasis.Search.ToricHeckeSymbols
import all Eisenstein.CuspBasis.Search.ToricHeckeRelations
import Mathlib.NumberTheory.Divisors

/-! # Reduction of a determinant-`n` Manin sum to upper triangular matrices

For each reduced matrix we split the edge at the cusp `-ε b / a`. Neighbouring pieces
cancel by the change of variables `z ↦ -ε/(ε z + q)`.
-/

public noncomputable section
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint MvPolynomial MulOpposite
open TauCeti TauCeti.ModularSymbols ModularGroup Finset
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N w : ℕ}

private theorem glue_edges (N w : ℕ) {ε : ℤ} (hs : ε = 1 ∨ ε = -1)
    {a b c d q : ℕ} (hl : b < a) (hc : c < d) (hb : 0 < b) (hq : a ≤ q * b) :
    toricEdge N w (ε * c) d (0 : ℚ) (-ε * b / a : ℚ) =
      toricEdge N w (ε * d) (↑(q * d - c : ℕ)) ∞ (-ε * ↑(q * b - a : ℕ) / b : ℚ) := by
  let δ : SL(2, ℤ) := ⟨!![0,-ε;ε,q], by rcases hs with rfl | rfl <;> simp⟩
  have hδ : (mapGL ℚ δ).val = !![0,-(ε : ℚ);ε,q] := by
    rw [coe_mapGL_int_rat_fin_two]
    simp [δ]
  have hi : mapGL ℚ δ • (∞ : OnePoint ℚ) = (0 : ℚ) := by
    rw [smul_infty_eq_ite, hδ]
    rcases hs with rfl | rfl <;> simp
  have hq' : c ≤ q * d := by
    have pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq; omega)
    exact hc.le.trans (Nat.le_mul_of_pos_left d pos)
  have hβ : mapGL ℚ δ • ((-ε * ↑(q * b - a : ℕ) / b : ℚ) : OnePoint ℚ) =
      (-ε * b / a : ℚ) := by
    have ha : 0 < a := by omega
    have hd : (ε : ℚ) * (-ε * ↑(q * b - a : ℕ) / b) + q = (a : ℚ) / b := by
      rw [Nat.cast_sub hq, Nat.cast_mul]
      rcases hs with rfl | rfl <;> push_cast <;> field_simp <;> ring
    simp only [smul_some_eq_ite, hδ, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, hd, ite_eq_right (show (a : ℚ) / b ≠ 0 by positivity), zero_mul, zero_add]
    rw [div_div_eq_mul_div]
  have h := toricEdge_mul N w δ (ε * c) d ∞ (-ε * ↑(q * b - a : ℕ) / b : ℚ)
  rw [hi, hβ] at h
  rw [h, Nat.cast_sub hq', Nat.cast_mul]
  congr 1 <;> simp only [δ, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  · ring
  · rcases hs with rfl | rfl <;> ring

private theorem edge_sum (N w n : ℕ) {ε : ℤ} (hs : ε = 1 ∨ ε = -1) :
    ∑ x ∈ reducedHeckeMatrices n, toricManinSymbol N w (ε * x.2.2.1) x.2.2.2 =
      ∑ x ∈ (reducedHeckeMatrices n).filter (fun x => x.2.2.1 = 0),
        toricEdge N w 0 x.2.2.2 ∞ (-ε * x.2.1 / x.1 : ℚ) := by
  let F := fun a b c d : ℕ => toricEdge N w (ε * c) d ∞ (-ε * b / a : ℚ)
  let G := fun a b c d : ℕ => toricEdge N w (ε * c) d (0 : ℚ) (-ε * b / a : ℚ)
  have endpoint : ∀ a c d, (a, 0, c, d) ∈ reducedHeckeMatrices n → G a 0 c d = 0 := by
    simp [G]
  have glued := sum_reducedHeckeMatrices_telescope n F G endpoint
    (fun _ _ _ _ _ hx hb hq _ =>
      glue_edges N w hs (mem_reducedHeckeMatrices.mp hx).1
        (mem_reducedHeckeMatrices.mp hx).2.1 hb hq)
  refine Eq.trans ?_ (glued.trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    rw [eq_sub_iff_add_eq]
    exact toricEdge_add N w _ _ _ _ _
  · refine sum_congr rfl fun x hx => ?_
    simp only [F, (mem_filter.mp hx).2, Nat.cast_zero, mul_zero]

private theorem boundary_sum {A : Type*} [AddCommMonoid A] (n : ℕ) (hn : n ≠ 0)
    (F : ℕ → ℕ → ℕ → A) :
    (∑ x ∈ (reducedHeckeMatrices n).filter (fun x => x.2.2.1 = 0), F x.1 x.2.1 x.2.2.2) =
      ∑ d ∈ n.divisors, ∑ b ∈ range (n / d), F (n / d) b d := by
  rw [sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2.2.2, x.2.1⟩) (fun x _ => (n / x.1, x.2, 0, x.1))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨hl, hd, he⟩, rfl⟩ := h
    simp only [mul_zero, add_zero] at he
    subst n
    simp [hd.ne', Nat.div_eq_of_eq_mul_left hd rfl, hl, Nat.ne_zero_of_lt hl]
  · rintro ⟨d, b⟩ h
    simp only [mem_sigma, Nat.mem_divisors, mem_range] at h
    exact mem_filter.mpr ⟨mem_reducedHeckeMatrices.mpr
      ⟨h.2, Nat.pos_of_dvd_of_pos h.1.1 (Nat.pos_of_ne_zero hn),
        by simpa using Nat.div_mul_cancel h.1.1⟩, rfl⟩
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨_, hd, he⟩, rfl⟩ := h
    simp only [mul_zero, add_zero] at he
    simp [Nat.div_eq_of_eq_mul_left hd he.symm]
  · intros; rfl
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_reducedHeckeMatrices] at h
    obtain ⟨⟨_, hd, he⟩, rfl⟩ := h
    simp only [mul_zero, add_zero] at he
    simp [Nat.div_eq_of_eq_mul_left hd he.symm]

private theorem period_one (N w d : ℕ) (t : ℚ) :
    toricEdge N w 0 d ∞ (t + 1 : ℚ) = toricEdge N w 0 d ∞ t := by
  simpa using toricEdge_mul N w T 0 d ∞ t

private theorem reflect_edge (N w a d : ℕ) :
    ∑ b ∈ range a, toricEdge N w 0 d ∞ (-(b : ℚ) / a : ℚ) =
    ∑ b ∈ range a, toricEdge N w 0 d ∞ ((b : ℚ) / a : ℚ) := by
  cases a with
  | zero => simp
  | succ a =>
    rw [sum_range_succ', sum_range_succ', ← sum_range_reflect]
    simp only [Nat.cast_zero, neg_zero]
    congr 1
    refine sum_congr rfl fun b hb => ?_
    rw [← period_one, show (-(↑(a - 1 - b + 1 : ℕ) : ℚ) / (a + 1 : ℕ) + 1) =
        (↑(b + 1 : ℕ) : ℚ) / (a + 1 : ℕ) by
      rw [mem_range] at hb
      rw [show a - 1 - b + 1 = a - b by omega, Nat.cast_sub hb.le]
      push_cast
      field_simp
      ring]

/-- A determinant-`n` sum of Manin symbols reduces to one upper triangular edge
for each positive factorization `n = ad` and residue `b` modulo `a`. -/
theorem sum_toricManinSymbol (N w : ℕ) (n : ℕ+) {ε : ℤ} (hs : ε = 1 ∨ ε = -1) :
    ∑ x ∈ reducedHeckeMatrices n, toricManinSymbol N w (ε * x.2.2.1) x.2.2.2 =
      ∑ d ∈ (n : ℕ).divisors, ∑ b ∈ range ((n : ℕ) / d),
        toricEdge N w 0 d ∞ ((b : ℚ) / ↑((n : ℕ) / d) : ℚ) := by
  rw [edge_sum N w n hs, boundary_sum n n.ne_zero
    (fun a b d => toricEdge N w 0 d ∞ (-ε * b / a : ℚ))]
  refine sum_congr rfl fun d _ => ?_
  rcases hs with rfl | rfl
  · simpa using reflect_edge N w ((n : ℕ) / d) d
  · simp

/-- Formula for the plus periods using upper triangular edges. -/
theorem sum_toricManinPeriod_edges {k : ℤ} [NeZero N] (hk : k = (w : ℤ) + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ+) :
    ∑ x ∈ reducedHeckeMatrices n, toricManinPeriod hk f x.2.2.1 x.2.2.2 =
      ∑ d ∈ (n : ℕ).divisors, ∑ b ∈ range ((n : ℕ) / d),
        periodMap ℂ (Gamma1 N) hk f (toricEdge N w 0 d ∞ ((b : ℚ) / ↑((n : ℕ) / d) : ℚ)) := by
  have plus := sum_toricManinSymbol N w n (Or.inl (rfl : (1 : ℤ) = 1))
  have minus := sum_toricManinSymbol N w n (Or.inr (rfl : (-1 : ℤ) = -1))
  simp only [one_mul] at plus
  simp only [neg_one_mul] at minus
  simp only [toricManinPeriod, ← sum_div, sum_add_distrib, ← map_sum, plus, minus, add_self_div_two]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
