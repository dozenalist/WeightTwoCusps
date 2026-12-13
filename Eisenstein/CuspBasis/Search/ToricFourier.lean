module

public import Eisenstein.CuspBasis.Search.ToricConvolution
public import Eisenstein.CuspBasis.Search.ToricWeightTwo
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Summing the toric series on the upper half-plane -/

public noncomputable section

open UpperHalfPlane CongruenceSubgroup
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The formal series `P` converges to `F` at every point of the upper half-plane. -/
def ToricSum (P : PowerSeries ℂ) (F : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n : ℕ => P.coeff n * Function.Periodic.qParam 1 z ^ n) (F z)

namespace ToricSum

variable {P Q : PowerSeries ℂ} {F G : ℍ → ℂ}

theorem add (h : ToricSum P F) (h' : ToricSum Q G) : ToricSum (P + Q) (F + G) := by
  intro z
  simpa only [map_add, add_mul, Pi.add_apply] using (h z).add (h' z)

theorem smul (h : ToricSum P F) (b : ℂ) : ToricSum (b • P) (b • F) := by
  intro z
  simpa only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] using (h z).mul_left b

/-- The Cauchy product is absolutely summable, with the convolution coefficients
of the formal product. -/
theorem mul (h : ToricSum P F) (h' : ToricSum Q G) : ToricSum (P * Q) (F * G) := by
  intro z
  have hf := (h z).summable.norm
  have hg := (h' z).summable.norm
  have hc := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg,
    (h z).tsum_eq, (h' z).tsum_eq] at hc
  apply hc.congr_fun
  intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  ring

theorem modular {N : ℕ} [NeZero N] {k : ℤ} (F : ModularForm (Gamma1 N) k) :
    ToricSum (qExpansion 1 F) F := by
  intro z
  exact ModularForm.hasSum_qExpansion F one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) z

private theorem change_const (h : ToricSum P F) (he : ∀ n : ℕ+, P.coeff n = Q.coeff n) :
    ToricSum Q (F + fun _ => Q.coeff 0 - P.coeff 0) := by
  intro z
  apply ((h z).add (hasSum_ite_eq (0 : ℕ) (Q.coeff 0 - P.coeff 0))).congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ite_false, add_zero]
    exact congrArg (· * Function.Periodic.qParam 1 z ^ n) (he ⟨n, Nat.pos_of_ne_zero hn⟩).symm

theorem eq_add_const (h : ToricSum P F) (h' : ToricSum Q G)
    (he : ∀ n : ℕ+, P.coeff n = Q.coeff n) :
    ∃ c : ℂ, F = G + fun _ => c :=
  ⟨P.coeff 0 - Q.coeff 0, funext fun z =>
    (h z).unique (h'.change_const (fun n => (he n).symm) z)⟩

theorem remove_const (h : ToricSum P F) (he : ∀ n : ℕ+, P.coeff n = Q.coeff n)
    (hz : Q.coeff 0 = 0) : ∃ c : ℂ, ToricSum Q (F + fun _ => c) := by
  exact ⟨-P.coeff 0, by simpa only [hz, zero_sub] using h.change_const he⟩

/-- At weight two the zero residue class is twice the uncorrected dilation,
up to its constant term. -/
theorem exceptional {N : ℕ} [NeZero N] :
    ∃ c : ℂ, ToricSum (toricSeries 2 (0 : ZMod N))
      ((2 : ℂ) • (fun z => (N : ℂ) * rawWeightTwoDilate ⟨N, NeZero.pos N⟩ z) + fun _ => c) := by
  let t : ℕ+ := ⟨N, NeZero.pos N⟩
  let ε : DirichletCharacter ℂ 1 := 1
  let P := PowerSeries.mk (fourierCoeff 2 ε ε t)
  have raw : ToricSum P (rawWeightTwoDilate t) := by
    intro z
    simpa only [P, PowerSeries.coeff_mk, smul_eq_mul] using
      hasSum_series 2 ε ε t levelOne_parity_two z
  apply ((raw.smul (N : ℂ)).smul 2).remove_const _ (toricSeries_coeff_zero ..)
  intro n
  have h := progressionCoeff_eq_character_sum 2 t (L := 1) 0 (by decide) n.ne_zero
  have sub (χ : DirichletCharacter ℂ 1) : χ = 1 := by
    ext x
    rw [Subsingleton.elim x 1, Units.val_one, map_one, map_one]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) (fun χ _ ne => (ne (sub χ)).elim)] at h
  have e : progressionCoeff 2 N 0 n = (N : ℂ) * fourierCoeff 2 ε ε t n := by
    simpa [t, ε, Subsingleton.elim ((0 : ZMod 1)⁻¹) 1] using h
  simp [toricSeries_coeff, P, e, two_mul]

end ToricSum

end WeightTwoCusps.Eisenstein.CuspBasis.Search
