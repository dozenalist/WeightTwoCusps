module

public import Eisenstein.CuspBasis.Search.ToricExtraction
public import Eisenstein.CuspBasis.Search.ToricFourier
public import Eisenstein.CuspBasis.Search.ToricRealization
import all Eisenstein.CuspBasis.Search.ToricFourier
import all Eisenstein.CuspBasis.Search.ToricGrading

/-!
# Recovering a toric expansion from positive Fourier coefficients

We allow the constant coefficient to be arbitrary. Interpolation extracts
exactly the requested weight and kills the exceptional weight-two factor.
-/

public noncomputable section
open UpperHalfPlane CongruenceSubgroup Polynomial
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N k : ℕ} [NeZero N]

/-- Coefficients represented by a convergent series whose weight-`k` part
is a sum of holomorphic toric singles and products. -/
def toricRows (N k : ℕ) [NeZero N] : Submodule ℂ (ℕ+ → ℂ) where
  carrier := {x | ∃ (P : PowerSeries ℂ) (F : ℍ → ℂ) (p : ℍ → ℂ[X]),
    (∀ n : ℕ+, P.coeff n = x n) ∧ ToricSum P F ∧ ToricGrade N F p ∧
      (fun z => (p z).coeff k) ∈ toricFunctions N k}
  zero_mem' := by
    refine ⟨0, 0, 0, by simp, ?_, ?_, ?_⟩
    · intro z
      simp
    · simpa using! ToricGrade.const N 0
    · simp only [Pi.zero_apply, coeff_zero]
      exact (toricFunctions N k).zero_mem
  add_mem' := by
    rintro _ _ ⟨P, F, p, hp, sp, gp, mp⟩ ⟨Q, G, q, hq, sq, gq, mq⟩
    refine ⟨P + Q, F + G, p + q, fun n => by simp [hp, hq], sp.add sq, gp.add gq, ?_⟩
    simp only [Pi.add_apply, coeff_add]
    exact (toricFunctions N k).add_mem mp mq
  smul_mem' := by
    rintro a _ ⟨P, F, p, hp, sp, gp, mp⟩
    refine ⟨a • P, a • F, a • p, fun n => by simp [hp], sp.smul a, gp.smul a, ?_⟩
    simp only [Pi.smul_apply, coeff_smul]
    exact (toricFunctions N k).smul_mem a mp

private theorem realize (w : ℕ+) (a : ZMod N) :
    ∃ (F : ℍ → ℂ) (G : ModularForm (Gamma1 N) (w : ℕ)) (c : ℂ),
      (G = 0 ∨ G ∈ toricForms N w) ∧ ToricSum (toricSeries w a) F ∧
        ToricGrade N F (fun z => C (G z) * X ^ (w : ℕ) + C c) := by
  by_cases h : (w : ℕ) ≠ 2 ∨ a ≠ 0
  · obtain ⟨G, eq⟩ := exists_toricSeries_modularForm w a h
    obtain ⟨c, hc⟩ := (ToricSum.modular G).remove_const eq (toricSeries_coeff_zero w a)
    refine ⟨_, G, c, Or.inr (mem_toricForms_of_residue w a G (fun n => ?_)), hc, ?_⟩
    · exact (eq n).trans (toricSeries_coeff ..)
    · exact (ToricGrade.modular G).add (ToricGrade.const N c)
  · push Not at h
    obtain ⟨hw, rfl⟩ := h
    obtain rfl : w = 2 := Subtype.ext hw
    obtain ⟨c, hc⟩ := ToricSum.exceptional (N := N)
    refine ⟨_, 0, c, Or.inl rfl, hc, ?_⟩
    have grade := (ToricGrade.exceptional (N := N) |>.smul 2).add (ToricGrade.const N c)
    have hz (z : ℍ) : (0 : ModularForm (Gamma1 N) ((↑(2 : ℕ+) : ℕ) : ℤ)) z = 0 := rfl
    simp only [hz, map_zero, zero_mul, zero_add]
    simpa only [smul_zero, zero_add] using! grade

theorem toricRows_single (hk : 0 < k) (w : ℕ+) (a : ZMod N) :
    (fun n : ℕ+ => (toricSeries w a).coeff n) ∈ toricRows N k := by
  obtain ⟨F, G, c, hG, sum, grade⟩ := realize w a
  exact ⟨_, _, _, fun _ => rfl, sum, grade, toricFunctions_single hk hG c⟩

theorem toricRows_pair (w v : ℕ+) (hk : (w : ℕ) + (v : ℕ) = k) (a b : ZMod N) :
    (fun n : ℕ+ => (toricSeries w a * toricSeries v b).coeff n) ∈ toricRows N k := by
  obtain ⟨F, G, c, hG, sf, gf⟩ := realize w a
  obtain ⟨H, J, d, hJ, sh, gh⟩ := realize v b
  exact ⟨_, _, _, fun _ => rfl, sf.mul sh, gf.mul gh, toricFunctions_pair hk hG hJ c d⟩

/-- The weight-`k` Fourier identity suffices for the holomorphic statement.
Constant terms do not enter because `k` is positive. -/
theorem toricExpansion_of_rows (hk : 0 < k) (F : ModularForm (Gamma1 N) k)
    (h : (fun n : ℕ+ => (qExpansion 1 F).coeff n) ∈ toricRows N k) : ToricExpansion F := by
  obtain ⟨P, G, p, hp, sum, grade, mem⟩ := h
  obtain ⟨c, rfl⟩ := sum.eq_add_const (ToricSum.modular F) hp
  have eq := grade.unique ((ToricGrade.modular F).add (ToricGrade.const N c))
  rw [eq] at mem
  simp only [Pi.add_apply, coeff_add, coeff_C_mul_X_pow, coeff_C, ite_true,
    hk.ne', ite_false, add_zero] at mem
  exact toricExpansion_of_mem mem

end WeightTwoCusps.Eisenstein.CuspBasis.Search
