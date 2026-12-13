module

public import Eisenstein.CuspBasis.Search.ToricCoefficients
import all Eisenstein.CuspBasis.Search.ToricCoefficients
import Mathlib.NumberTheory.BernoulliPolynomials

/-! # The correction terms in the toric expansion

Positive Fourier coefficients in Borisov–Gunnells, *Toric modular forms of higher
weight*, Proposition 4.4 and Lemmas 5.7–5.8. For the second correction, a Bernoulli
polynomial gives an explicit antidifference on each residue class. Taking the odd
part of the resulting polynomial recovers the half-weight endpoints of the sum.
-/

public noncomputable section
open Finset Polynomial
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N : ℕ} [NeZero N]

private theorem weighted_progressionCoeff (j : ℕ) (c : ZMod N → ℂ) (n : ℕ) :
    ∑ a : ZMod N, c a * progressionCoeff ⟨j + 1, by omega⟩ N a.val n =
      ∑ d ∈ n.divisors, c d * (d : ℂ) ^ j := by
  simp only [progressionCoeff, mul_sum, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => by simp [mul_ite]

/-- The degree-`j` part of Proposition 4.4. The same linear combination of
signed residue classes works for every positive Fourier coefficient. -/
theorem signed_progressionCoeff (j : ℕ) (c : ZMod N → ℂ) (n : ℕ) :
    ∑ a : ZMod N, c a * (progressionCoeff ⟨j + 1, by omega⟩ N a.val n +
      (-1 : ℂ) ^ (j + 1) * progressionCoeff ⟨j + 1, by omega⟩ N (-a).val n) =
      ∑ d ∈ n.divisors, (c d * (d : ℂ) ^ j - c (-d) * (-(d : ℂ)) ^ j) := by
  simp_rw [mul_add]
  rw [sum_add_distrib, weighted_progressionCoeff,
    ← Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => c a * _)]
  simp only [Equiv.neg_apply, neg_neg, ← mul_assoc]
  rw [weighted_progressionCoeff j (fun a => c (-a) * (-1) ^ (j + 1)), ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [pow_succ, neg_eq_neg_one_mul (d : ℂ), mul_pow]
  ring

private def residuePrimitive (j : ℕ) (a : ZMod N) : ℂ[X] :=
  C ((N : ℂ) ^ j / (j + 1 : ℂ)) *
    ((Polynomial.bernoulli (j + 1)).map (algebraMap ℚ ℂ)).comp
      ((X + C (a.val : ℂ)) * C (N : ℂ)⁻¹)

private theorem residuePrimitive_natDegree (j : ℕ) (a : ZMod N) :
    (residuePrimitive j a).natDegree ≤ j + 1 := by
  have hb : (Polynomial.bernoulli (j + 1)).natDegree ≤ j + 1 := by
    rw [Polynomial.bernoulli_def]
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le _).trans (mem_range_succ_iff.mp hi)
  unfold residuePrimitive
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  refine natDegree_comp_le.trans ((Nat.mul_le_mul (natDegree_map_le.trans hb) ?_).trans
    (Nat.mul_one (j + 1)).le)
  apply natDegree_mul_le.trans
  rw [natDegree_C, Nat.add_zero]
  exact (natDegree_add_le ..).trans (by simp)

private theorem residuePrimitive_step (j : ℕ) (a : ZMod N) (z : ℂ) :
    (residuePrimitive j (a - 1)).eval (z + 1) - (residuePrimitive j a).eval z =
      if a = 0 then z ^ j else 0 := by
  simp only [residuePrimitive, eval_mul, eval_C, eval_comp, eval_add, eval_X,
    eval_map_algebraMap]
  by_cases ha : a = 0
  · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hval : ((-1 : ZMod N).val : ℂ) + 1 = N := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
      rw [ZMod.val_neg_one, Nat.cast_add, Nat.cast_one]
    have hshift : (z + 1 + ((-1 : ZMod N).val : ℂ)) * (N : ℂ)⁻¹ =
        1 + z * (N : ℂ)⁻¹ := by
      field_simp
      linear_combination hval
    have hb := congrArg (aeval (z * (N : ℂ)⁻¹)) (bernoulli_comp_one_add_X (j + 1))
    simp only [aeval_comp, map_add, map_one, aeval_X, map_mul, map_pow,
      Nat.add_sub_cancel, nsmul_eq_mul, map_natCast, Nat.cast_add, Nat.cast_one] at hb
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [ite_eq_left ha, ha, zero_sub, ZMod.val_zero, Nat.cast_zero, add_zero, hshift, hb,
      mul_add, add_sub_cancel_left, mul_pow, inv_pow]
    field_simp
  · have hv : 1 ≤ a.val := ZMod.val_pos.mpr ha
    have hs : (a - 1).val = a.val - 1 := by
      rw [show a - 1 = ((a.val - 1 : ℕ) : ZMod N) by simp [Nat.cast_sub hv],
        ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt a.val_lt)]
    rw [ite_eq_right ha, hs, Nat.cast_sub hv, Nat.cast_one,
      show z + 1 + ((a.val : ℂ) - 1) = z + a.val by ring, sub_self]

private theorem periodic_antidifference (j : ℕ) (c : ZMod N → ℂ) :
    ∃ P : ZMod N → ℂ[X], (∀ a, (P a).natDegree ≤ j + 1) ∧
      ∀ z : ℤ, (P (z + 1)).eval ((z : ℂ) + 1) - (P z).eval (z : ℂ) = c z * (z : ℂ) ^ j := by
  refine ⟨fun a => ∑ b, C (c b) * residuePrimitive j (b - a), ?_, ?_⟩
  · intro a
    refine natDegree_sum_le_of_forall_le _ _ fun b _ => natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact residuePrimitive_natDegree _ _
  · intro z
    simp only [eval_finsetSum, eval_mul, eval_C, ← sum_sub_distrib, ← mul_sub,
      ← sub_sub, residuePrimitive_step, sub_eq_zero, mul_ite, mul_zero]
    simp

private theorem symbol_antidifference (K : ℕ) (R : ℤ → ℤ → ℂ)
    (c : ℕ → ZMod N → ZMod N → ℂ)
    (hR : ∀ m n : ℤ, R m n = ∑ j ∈ range (K + 1),
      c j m n * (m : ℂ) ^ (K - j) * (n : ℂ) ^ j) :
    ∃ (H : ℤ → ℤ → ℂ) (Q : ZMod N → ℂ[X]), (∀ a, (Q a).natDegree ≤ K + 1) ∧
      (∀ m, H m 0 = 0) ∧ (∀ m, H m m = (Q m).eval (m : ℂ)) ∧
      ∀ m n, H m (n + 1) - H m n = R m n := by
  choose P hp hs using fun j a => periodic_antidifference j (c j a)
  refine ⟨fun m n => ∑ j ∈ range (K + 1), (m : ℂ) ^ (K - j) *
    ((P j m n).eval (n : ℂ) - (P j m 0).eval 0), fun a => ∑ j ∈ range (K + 1),
      X ^ (K - j) * (P j a a - C ((P j a 0).eval 0)), ?_, ?_, ?_, ?_⟩
  · intro a
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    refine (Nat.add_le_add_left ((natDegree_sub_le ..).trans
      (max_le (hp j a a) (by simp))) _).trans ?_
    have := mem_range.mp hj
    omega
  · intro m
    simp
  · intro m
    simp [eval_finsetSum]
  · intro m n
    rw [hR, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_sub, sub_sub_sub_cancel_right, Int.cast_add, Int.cast_one, Int.cast_add,
      Int.cast_one, hs]
    ring

private theorem symbol_sum_eq_odd_part (R H : ℤ → ℤ → ℂ)
    (he : ∀ m n, R (-m) (-n) = R m n) (hd : ∀ m, R m m = 0)
    (hz : ∀ m, H m 0 = 0) (hs : ∀ m n, H m (n + 1) - H m n = R m n)
    {d : ℕ} (hp : 0 < d) :
    R d 0 + 2 * ∑ e ∈ Ico 1 d, R d e = H d d - H (-d) (-d) := by
  have pos : ∑ e ∈ range d, R d e = H d d := by
    simpa [hz, hs] using sum_range_sub (fun e : ℕ => H d e) d
  have neg : ∑ e ∈ range d, R d ((e : ℤ) + 1) = - H (-d) (-d) := by
    have step (e : ℕ) : H (-d) (-e) - H (-d) (-(↑e + 1)) = R d ((e : ℤ) + 1) := by
      rw [← he, ← hs, show -((e : ℤ) + 1) + 1 = -e by ring]
    simpa only [hz, step, Nat.cast_add, Nat.cast_one, Nat.cast_zero, neg_zero, zero_sub]
      using sum_range_sub' (fun e : ℕ => H (-d) (-e)) d
  have sums : ∑ e ∈ range d, R d ((e : ℤ) + 1) + R d 0 = ∑ e ∈ range d, R d e := by
    simpa [hd] using ((sum_range_succ' (fun e : ℕ => R d e) d).symm.trans
      (sum_range_succ (fun e : ℕ => R d e) d))
  rw [sum_Ico_eq_sub (fun e : ℕ => R d e) hp, sum_range_one, Nat.cast_zero, pos]
  rw [pos, neg] at sums
  linear_combination -sums

/-- Proposition 4.7 with the weight bound. Subtraction at opposite arguments
gives the odd residue polynomial, without dividing by two. -/
theorem toricCorrectionPolynomial (K : ℕ) (R : ℤ → ℤ → ℂ)
    (c : ℕ → ZMod N → ZMod N → ℂ)
    (hR : ∀ m n : ℤ, R m n = ∑ j ∈ range (K + 1),
      c j m n * (m : ℂ) ^ (K - j) * (n : ℂ) ^ j)
    (he : ∀ m n, R (-m) (-n) = R m n) (hd : ∀ m, R m m = 0) :
    ∃ Q : ZMod N → ℂ[X], (∀ a, (Q a).natDegree ≤ K + 1) ∧ ∀ d : ℕ, 0 < d →
      R d 0 + 2 * ∑ e ∈ Ico 1 d, R d e =
        (Q d).eval (d : ℂ) - (Q (-d)).eval (-(d : ℂ)) := by
  obtain ⟨H, Q, hQ, hz, hdiag, hs⟩ := symbol_antidifference K R c hR
  refine ⟨Q, hQ, fun d hp => ?_⟩
  rw [symbol_sum_eq_odd_part R H he hd hz hs hp, hdiag, hdiag]
  simp

/-- Lemma 5.8 on positive Fourier coefficients. The second correction term is
a sum of signed series of weights at most `K + 2`, the original weight. -/
theorem toricCorrection₂ (K : ℕ) (R : ℤ → ℤ → ℂ)
    (c : ℕ → ZMod N → ZMod N → ℂ)
    (hR : ∀ m n : ℤ, R m n = ∑ j ∈ range (K + 1),
      c j m n * (m : ℂ) ^ (K - j) * (n : ℂ) ^ j)
    (he : ∀ m n, R (-m) (-n) = R m n) (hd : ∀ m, R m m = 0)
    (S : Submodule ℂ (ℕ+ → ℂ))
    (hS : ∀ w : ℕ+, (w : ℕ) ≤ K + 2 → ∀ a : ZMod N, (fun n : ℕ+ =>
      progressionCoeff w N a.val n + (-1 : ℂ) ^ (w : ℕ) *
        progressionCoeff w N (-a).val n) ∈ S) :
    (fun n : ℕ+ => ∑ d ∈ (n : ℕ).divisors,
      (R d 0 + 2 * ∑ e ∈ Ico 1 d, R d e)) ∈ S := by
  obtain ⟨Q, deg, eq⟩ := toricCorrectionPolynomial K R c hR he hd
  convert S.sum_mem (t := range (K + 2)) (fun j hj => S.sum_mem (t := univ)
    (fun a _ => S.smul_mem ((Q a).coeff j)
      (hS ⟨j + 1, by omega⟩ (mem_range.mp hj) a))) using 1
  funext n
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ (sum_congr (rfl : range (K + 2) = _) fun j _ =>
    (signed_progressionCoeff j (fun a => (Q a).coeff j) n).symm)
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [eq _ (Nat.pos_of_mem_divisors hd), eval_eq_sum_range' (Nat.lt_succ_of_le (deg _)),
    eval_eq_sum_range' (Nat.lt_succ_of_le (deg _)), sum_sub_distrib]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
