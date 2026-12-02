module

public import Eisenstein.TorsionWeightOneQRows
public import Eisenstein.TorsionWeightOneModular
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-! # Regrouping the weight-one Lambert series

The two positive indices in each Lambert term contribute frequency `k m`.
Absolute convergence permits regrouping by this product; the resulting
finite divisor sums are the torsion form's positive Fourier coefficients.
-/

@[expose] public noncomputable section

open Complex Finset
open UpperHalfPlane hiding I
open scoped Real Topology

namespace WeightTwoCusps.Eisenstein

private theorem summable_lambert_pairs (N : ℕ) [NeZero N] (b : ZMod N) (z : ℍ) :
    Summable (fun p : ℕ+ × ℕ+ ↦ ZMod.stdAddChar (b * (p.2 : ZMod N)) *
      Function.Periodic.qParam N z ^ (p.1 * p.2 : ℕ)) := by
  let q := Function.Periodic.qParam N z
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr (NeZero.pos N)) z.2
  have h := summable_prod_mul_pow 0 (by simpa using hq : ‖‖q‖‖ < 1)
  apply (h.mul_left (∑ j : ZMod N, ‖ZMod.stdAddChar j‖)).of_norm_bounded
  intro p
  simp only [norm_mul, norm_pow, pow_zero, one_mul, q]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j : ZMod N ↦ ‖ZMod.stdAddChar j‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)) (by positivity)

/-- Each family of positive horizontal Lambert rows is unconditionally summable. -/
theorem summable_torsionWeightOneLambert (N : ℕ) [NeZero N] (b : ZMod N) (z : ℍ) :
    Summable (fun k : ℕ+ ↦ torsionWeightOneLambert N k b z) :=
  (summable_lambert_pairs N b z).prod

private def residueWeight {N : ℕ} [NeZero N] (a b : ZMod N) (k m : ℕ) : ℂ :=
  if (k : ZMod N) = a then ZMod.stdAddChar (b * (m : ZMod N)) else 0

private theorem hasSum_lambert_class (N : ℕ) [NeZero N] (a b : ZMod N) (z : ℍ) :
    HasSum (fun n : ℕ ↦ (∑ d ∈ n.divisors, residueWeight a b (n / d) d) *
      Function.Periodic.qParam N z ^ n)
      (∑' k : ℕ+, if (k : ZMod N) = a then torsionWeightOneLambert N k b z else 0) := by
  let q := Function.Periodic.qParam N z
  let f (k m : ℕ) := residueWeight a b k m * q^(k*m)
  have hfs : Summable (fun p : ℕ+ × ℕ+ ↦ f p.1 p.2) := by
    apply (summable_lambert_pairs N b z).norm.of_norm_bounded
    intro p
    by_cases h : ((p.1 : ℕ) : ZMod N) = a
    · simp [f, residueWeight, h, q]
    · simp [f, residueWeight, h]
  have hrow (k : ℕ+) : (∑' m : ℕ+, f k m) =
      if (k : ZMod N) = a then torsionWeightOneLambert N k b z else 0 := by
    by_cases h : ((k : ℕ) : ZMod N) = a <;> simp [f, residueWeight, h, torsionWeightOneLambert, q]
  have hgroup (n : ℕ+) : (∑ x ∈ (n : ℕ).divisorsAntidiagonal, f x.1 x.2) =
      (∑ d ∈ (n : ℕ).divisors, residueWeight a b (n / d) d) * q ^ (n : ℕ) := by
    rw [← Nat.sum_divisorsAntidiagonal' (f := residueWeight a b), Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [f, (Nat.mem_divisorsAntidiagonal.mp hx).1]
  have H := hfs.hasSum.sum_divisorsAntidiagonal
  simp_rw [hgroup] at H
  rw [hfs.tsum_prod, tsum_congr hrow] at H
  have H' := (hasSum_pnat_iff (f := fun n : ℕ ↦ (∑ d ∈ n.divisors,
    residueWeight a b (n / d) d) * q^n)).mp H
  simpa [q] using H'

/-- The difference of the two residue-class Lambert sums gives all positive Fourier coefficients. -/
theorem hasSum_torsionWeightOneLambert_fourier (N : ℕ) [NeZero N] (a b : ZMod N) (z : ℍ) :
    HasSum (fun n : ℕ ↦ (if n = 0 then 0 else torsionWeightOneFourierCoeff N a b n) *
      Function.Periodic.qParam N z ^ n)
      ((-2 * π * I / N) * ∑' k : ℕ+,
        ((if (k : ZMod N) = a then torsionWeightOneLambert N k b z else 0) -
         (if (k : ZMod N) = -a then torsionWeightOneLambert N k (-b) z else 0))) := by
  have hs (a b : ZMod N) : Summable (fun k : ℕ+ ↦
      if (k : ZMod N) = a then torsionWeightOneLambert N k b z else 0) := by
    apply ((summable_torsionWeightOneLambert N b z).indicator {k : ℕ+ | (k : ZMod N) = a}).congr
    intro k
    by_cases hk : (k : ZMod N) = a
    · rw [Set.indicator_of_mem (show k ∈ {j : ℕ+ | (j : ZMod N) = a} from hk), ite_eq_left hk]
    · rw [Set.indicator_of_notMem (show k ∉ {j : ℕ+ | (j : ZMod N) = a} from hk), ite_eq_right hk]
  rw [(hs a b).tsum_sub (hs (-a) (-b))]
  apply (((hasSum_lambert_class N a b z).sub (hasSum_lambert_class N (-a) (-b) z)).mul_left
    (-2 * π * I / N)).congr_fun
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, torsionWeightOneFourierCoeff, residueWeight, Finset.sum_sub_distrib, sub_mul, mul_assoc]

/-- Including the zero-frequency coefficient gives the entire torsion Fourier series. -/
theorem hasSum_torsionWeightOneFourierCoeff (N : ℕ) [NeZero N] (a b : ZMod N) (z : ℍ) :
    HasSum (fun n : ℕ ↦ torsionWeightOneFourierCoeff N a b n * Function.Periodic.qParam N z ^ n)
      (torsionWeightOneFourierCoeff N a b 0 + (-2 * π * I / N) * ∑' k : ℕ+,
        ((if (k : ZMod N) = a then torsionWeightOneLambert N k b z else 0) -
         (if (k : ZMod N) = -a then torsionWeightOneLambert N k (-b) z else 0))) := by
  refine ((hasSum_ite_eq 0 (torsionWeightOneFourierCoeff N a b 0)).add
    (hasSum_torsionWeightOneLambert_fourier N a b z)).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn <;> simp_all

/-- At period N the Fourier coefficients of every torsion modular form are the stated
finite divisor sums, with the cotangent or first Bernoulli constant in degree zero. -/
theorem torsionWeightOneMF_qExpansion_coeff (N : ℕ) [NeZero N] (A : Fin 2 → ℤ) (n : ℕ) :
    (qExpansion (N : ℝ) (torsionWeightOneMF N A)).coeff n =
      torsionWeightOneFourierCoeff N (A 0 : ZMod N) (A 1 : ZMod N) n := by
  let a : ZMod N := A 0
  let b : ZMod N := A 1
  have hA : torsionWeightOne N ![(a.val:ℤ),(b.val:ℤ)] = torsionWeightOne N A := by
    apply torsionWeightOne_congr
    intro i
    fin_cases i <;> simp [a,b]
  refine (ModularFormClass.qExpansion_coeff_unique (Nat.cast_pos.mpr (NeZero.pos N))
    (f := torsionWeightOneMF N A) (by simp) (fun z ↦ ?_) n).symm
  change HasSum (fun m : ℕ ↦ torsionWeightOneFourierCoeff N a b m *
    Function.Periodic.qParam N z ^ m) (torsionWeightOne N A z)
  rw [← hA, torsionWeightOne_eq_const_add_lambert N a b z (fun t ↦ summable_torsionWeightOneLambert N t z)]
  exact hasSum_torsionWeightOneFourierCoeff N a b z

end WeightTwoCusps.Eisenstein
