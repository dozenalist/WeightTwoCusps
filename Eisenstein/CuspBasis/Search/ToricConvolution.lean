module

public import Eisenstein.CuspBasis.Search.ToricReindex
public import Eisenstein.CuspBasis.Search.ToricCorrection
public import Mathlib.RingTheory.PowerSeries.Basic
import all Eisenstein.CuspBasis.Search.ToricCoefficients
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum

/-! # Convolution of the toric divisor sums

The change of variables in §5.5 of Borisov–Gunnells, *Toric modular forms of
higher weight*. The plus symmetry identifies the four signs from the two
residue classes in each toric factor with two copies of the required difference.
-/

public noncomputable section
open Finset
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N : ℕ}

/-- Signed toric divisor series with its constant term removed. -/
def toricSeries (w : ℕ+) (a : ZMod N) : PowerSeries ℂ :=
  PowerSeries.mk fun n => progressionCoeff w N a.val n +
    (-1 : ℂ) ^ (w : ℕ) * progressionCoeff w N (-a).val n

theorem toricSeries_coeff (w : ℕ+) (a : ZMod N) (n : ℕ) :
    (toricSeries w a).coeff n = progressionCoeff w N a.val n +
      (-1 : ℂ) ^ (w : ℕ) * progressionCoeff w N (-a).val n :=
  PowerSeries.coeff_mk ..

@[simp]
theorem toricSeries_coeff_zero (w : ℕ+) (a : ZMod N) : (toricSeries w a).coeff 0 = 0 := by
  simp [toricSeries_coeff, progressionCoeff]

variable [NeZero N]

private theorem partitions_eq_antidiagonal (n : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ p ∈ toricPartitions n, f p.2.2.1 p.2.2.2 =
      ∑ t ∈ antidiagonal n, ∑ x ∈ t.1.divisors, ∑ y ∈ t.2.divisors, f x y := by
  simp_rw [← sum_product']
  rw [sum_sigma']
  apply sum_nbij' (fun (m, l, x, y) => ⟨(m * x, l * y), x, y⟩)
    (fun p => (p.1.1 / p.2.1, p.1.2 / p.2.2, p.2.1, p.2.2))
  · rintro ⟨m, l, x, y⟩ h
    obtain ⟨hm, hl, hx, hy, rfl⟩ := mem_toricPartitions.mp h
    simp [mem_sigma, Nat.mem_divisors, hm.ne', hl.ne', hx.ne', hy.ne']
  · rintro ⟨⟨u, v⟩, x, y⟩ h
    simp only [mem_sigma, mem_antidiagonal, mem_product] at h
    obtain ⟨rfl, hx, hy⟩ := h
    have pos {u x : ℕ} (h : x ∈ u.divisors) : 0 < u / x :=
      Nat.div_pos (Nat.le_of_dvd (Nat.ne_zero_of_mem_divisors h).bot_lt
        (Nat.dvd_of_mem_divisors h)) (Nat.pos_of_mem_divisors h)
    refine mem_toricPartitions.mpr ⟨pos hx, pos hy, Nat.pos_of_mem_divisors hx,
      Nat.pos_of_mem_divisors hy, ?_⟩
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hx),
      Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hy)]
  · rintro ⟨m, l, x, y⟩ h
    obtain ⟨_, _, hx, hy, _⟩ := mem_toricPartitions.mp h
    simp [Nat.mul_div_cancel _ hx, Nat.mul_div_cancel _ hy]
  · rintro ⟨⟨u, v⟩, x, y⟩ h
    simp only [mem_sigma, mem_product] at h
    simp [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors h.2.1),
      Nat.div_mul_cancel (Nat.dvd_of_mem_divisors h.2.2)]
  · rintro ⟨m, l, x, y⟩ _
    rfl

private def signedPartitionSum : (ℤ → ℤ → ℂ) →ₗ[ℂ] (ℕ+ → ℂ) where
  toFun F n := ∑ p ∈ toricPartitions n,
    (F p.2.2.1 p.2.2.2 - F (-p.2.2.1) p.2.2.2 - F p.2.2.1 (-p.2.2.2) +
      F (-p.2.2.1) (-p.2.2.2))
  map_add' F G := by
    funext n
    simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  map_smul' r F := by
    funext n
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun p _ => by ring

private def residuePower (j : ℕ) (a : ZMod N) (x : ℤ) : ℂ :=
  if (x : ZMod N) = a then (x : ℂ) ^ j else 0

private theorem toricSeries_coeff_residuePower (j : ℕ) (a : ZMod N) (n : ℕ) :
    (toricSeries ⟨j + 1, by omega⟩ a).coeff n =
      ∑ d ∈ n.divisors, (residuePower j a d - residuePower j a (-d)) := by
  simp only [toricSeries, PowerSeries.coeff_mk]
  simpa [residuePower, ite_mul] using
    signed_progressionCoeff j (fun b => if b = a then 1 else 0) n

private theorem signedPartitionSum_residuePower (r s : ℕ) (a b : ZMod N) :
    signedPartitionSum (fun x y => residuePower r a x * residuePower s b y) =
      (fun n : ℕ+ => (toricSeries ⟨r + 1, by omega⟩ a *
        toricSeries ⟨s + 1, by omega⟩ b).coeff n) := by
  funext n
  simp only [signedPartitionSum, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mul,
    toricSeries_coeff_residuePower]
  simp_rw [sum_mul, mul_sum]
  refine Eq.trans ?_ (partitions_eq_antidiagonal n (fun x y =>
    (residuePower r a x - residuePower r a (-x)) *
    (residuePower s b y - residuePower s b (-y))))
  exact sum_congr rfl fun p _ => by ring

private theorem toric_symbol_expansion (K : ℕ) (R : ℤ → ℤ → ℂ)
    (c : ℕ → ZMod N → ZMod N → ℂ)
    (hR : ∀ m n : ℤ, R m n = ∑ j ∈ range (K + 1),
      c j m n * (m : ℂ) ^ (K - j) * (n : ℂ) ^ j) :
    (fun x y => R x (x + y)) =
      ∑ j ∈ range (K + 1), ∑ s ∈ range (j + 1), ∑ a : ZMod N, ∑ b : ZMod N,
        (c j a (a + b) * (j.choose s : ℂ)) •
          (fun x y => residuePower (K - s) a x * residuePower s b y) := by
  funext x y
  rw [hR]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
  apply sum_congr rfl
  intro j hj
  rw [add_comm (x : ℂ), add_pow, mul_sum]
  apply sum_congr rfl
  intro s hs
  simp only [mem_range] at hj hs
  simp [residuePower, mul_ite, ite_mul, show K - s = (K - j) + (j - s) by omega,
    pow_add]
  ring

/-- The positive coefficients of §5.5 are in the span of convolutions of
signed residue series of complementary positive weights. -/
theorem toricConvolution (K : ℕ) (R : ℤ → ℤ → ℂ)
    (c : ℕ → ZMod N → ZMod N → ℂ)
    (hR : ∀ m n : ℤ, R m n = ∑ j ∈ range (K + 1),
      c j m n * (m : ℂ) ^ (K - j) * (n : ℂ) ^ j)
    (he : ∀ m n, R (-m) (-n) = R m n)
    (S : Submodule ℂ (ℕ+ → ℂ))
    (hS : ∀ w v : ℕ+, (w : ℕ) + (v : ℕ) = K + 2 → ∀ a b : ZMod N,
      (fun n : ℕ+ => (toricSeries w a * toricSeries v b).coeff n) ∈ S) :
    (fun n : ℕ+ => ∑ p ∈ toricPartitions n,
      (R p.2.2.1 ((p.2.2.1 : ℤ) + p.2.2.2) - R p.2.2.1 ((p.2.2.1 : ℤ) - p.2.2.2))) ∈ S := by
  have hm : signedPartitionSum (fun x y => R x (x + y)) ∈ S := by
    rw [toric_symbol_expansion K R c hR]
    simp only [map_sum, map_smul, signedPartitionSum_residuePower]
    refine S.sum_mem fun j hj => S.sum_mem fun s hs => S.sum_mem fun a _ =>
      S.sum_mem fun b _ => S.smul_mem _ (hS _ _ ?_ a b)
    simp only [mem_range] at hj hs
    change K - s + 1 + (s + 1) = K + 2
    omega
  convert S.smul_mem ((2 : ℂ)⁻¹) hm using 1
  funext n
  simp only [signedPartitionSum, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  apply sum_congr rfl
  rintro ⟨m, l, x, y⟩ _
  simp only
  rw [show -(x : ℤ) + y = -((x : ℤ) - y) by ring,
    show -(x : ℤ) + -y = -((x : ℤ) + y) by ring, he, he, ← sub_eq_add_neg]
  ring

end WeightTwoCusps.Eisenstein.CuspBasis.Search
