module

public import Eisenstein.CuspBasis.Search.ToricSpan
public import Eisenstein.CuspBasis.Search.ToricGrading
import all Eisenstein.CuspBasis.Search.ToricSpan

/-! # The homogeneous part of a sum of toric singles and products -/

public noncomputable section
open UpperHalfPlane CongruenceSubgroup Polynomial
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N k : ℕ} [NeZero N]

/-- The underlying functions of weight-`k` toric expressions at this level. -/
def toricFunctions (N k : ℕ) [NeZero N] : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | ∃ F : ModularForm (Gamma1 N) k, ToricExpansion F ∧ f = F}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    exact ⟨F + G, Submodule.add_mem _ hF hG, by simp⟩
  smul_mem' := by
    rintro a _ ⟨F, hF, rfl⟩
    exact ⟨a • F, Submodule.smul_mem _ a hF, by simp⟩

theorem toricExpansion_of_mem {F : ModularForm (Gamma1 N) k}
    (h : (F : ℍ → ℂ) ∈ toricFunctions N k) : ToricExpansion F := by
  obtain ⟨G, hG, eq⟩ := h
  exact (DFunLike.ext' eq : F = G) ▸ hG

theorem toricFunctions_single {w : ℕ+} (hk : 0 < k)
    {F : ModularForm (Gamma1 N) (w : ℕ)} (hF : F = 0 ∨ F ∈ toricForms N w) (c : ℂ) :
    (fun z => (C (F z) * X ^ (w : ℕ) + C c).coeff k) ∈ toricFunctions N k := by
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C, hk.ne', ite_false, add_zero]
  by_cases e : k = (w : ℕ)
  · subst k
    simp only [ite_true]
    rcases hF with rfl | hF
    · exact (toricFunctions N _).zero_mem
    · exact ⟨F, Submodule.subset_span (Or.inl ⟨w, rfl, F, hF, rfl⟩), rfl⟩
  · simp only [e, ite_false]
    exact (toricFunctions N _).zero_mem

omit [NeZero N] in
private theorem coe_transport {w v : ℤ} (h : w = v) (F : ModularForm (Gamma1 N) w) :
    ((h ▸ F : ModularForm (Gamma1 N) v) : ℍ → ℂ) = F := by
  subst v
  rfl

theorem toricFunctions_pair {w v : ℕ+} (hk : (w : ℕ) + (v : ℕ) = k)
    {F : ModularForm (Gamma1 N) (w : ℕ)} (hF : F = 0 ∨ F ∈ toricForms N w)
    {G : ModularForm (Gamma1 N) (v : ℕ)} (hG : G = 0 ∨ G ∈ toricForms N v)
    (c d : ℂ) :
    (fun z => ((C (F z) * X ^ (w : ℕ) + C c) *
      (C (G z) * X ^ (v : ℕ) + C d)).coeff k) ∈ toricFunctions N k := by
  have e (z : ℍ) : (C (F z) * X ^ (w : ℕ) + C c) * (C (G z) * X ^ (v : ℕ) + C d) =
      C (F z * G z) * X ^ k + C (F z * d) * X ^ (w : ℕ) +
      C (c * G z) * X ^ (v : ℕ) + C (c * d) := by
    rw [← hk, pow_add]
    simp only [map_mul]
    ring
  have := w.pos
  have := v.pos
  simp only [e, coeff_add, coeff_C_mul_X_pow, coeff_C, ite_true,
    show k ≠ (w : ℕ) by omega, show k ≠ (v : ℕ) by omega, show k ≠ 0 by omega,
    ite_false, add_zero]
  rcases hF with rfl | hF
  · simp only [zero_apply, zero_mul]
    exact (toricFunctions N k).zero_mem
  rcases hG with rfl | hG
  · simp only [zero_apply, mul_zero]
    exact (toricFunctions N k).zero_mem
  have h : ((w : ℕ) : ℤ) + ((v : ℕ) : ℤ) = k := by exact_mod_cast hk
  refine ⟨h ▸ F.mul G, Submodule.subset_span (Or.inr ⟨(w : ℕ), (v : ℕ), h,
    by exact_mod_cast w.pos, by exact_mod_cast v.pos, F, ⟨w, rfl, F, hF, rfl⟩,
    G, ⟨v, rfl, G, hG, rfl⟩, rfl⟩), ?_⟩
  rw [coe_transport]
  rfl

end WeightTwoCusps.Eisenstein.CuspBasis.Search
