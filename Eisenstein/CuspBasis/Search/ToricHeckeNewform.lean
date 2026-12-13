module

public import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.CoefficientFormula

/-! # Upper triangular formula for the Hecke action on a newform

At a composite index `n` we use the full Hecke operator. Its cosets are indexed by
all positive factorizations `ad = n` and all residues `b` modulo `a`, weighted by
the nebentypus at `d`.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane Finset
open HeckeRing.GL2 HeckeRing.GLn TauCeti Function
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

local notation "𝕢" => Function.Periodic.qParam

variable {N : ℕ} [NeZero N] {k : ℤ}

private theorem hasSum_scaled_upperTri (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (τ : ℍ) :
    HasSum (fun m : ℕ =>
      (if d ∣ m then (d : ℂ) ^ (k - 1) * (qExpansion 1 f).coeff (a * (m / d)) else 0) *
        𝕢 1 (τ : ℂ) ^ m)
      ((heckeSlashUpperTri k a f ∣[k] (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ)) τ) := by
  have : NeZero d := ⟨hd.ne'⟩
  have per := one_mem_strictPeriods_Gamma1_map N
  have hfper : Periodic (f ∘ ofComplex) 1 := by
    simpa only [Complex.ofReal_one] using SlashInvariantFormClass.periodic_comp_ofComplex f per
  have hs := hasSum_qExpansion_heckeSlashUpperTri k a ha hfper (ModularFormClass.holo f)
    (ModularFormClass.bdd_at_infty f) (scaleGL d • τ)
  rw [slash_natDiagGL_d_one_apply]
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ hd.ne') ?_).mp ?_
  · intro m hm
    have : ¬ d ∣ m := fun ⟨j, hj⟩ => hm ⟨j, hj.symm⟩
    simp [this]
  · refine (hs.mul_left ((d : ℂ) ^ (k - 1))).congr_fun fun m => ?_
    simp only [qParam_one_scaleGL_smul]
    simp [hd, pow_mul, mul_assoc]

private theorem coefficient_formula (g : Newform N k) (n : ℕ+) (m : ℕ) :
    (qExpansion 1 g.toCuspForm).coeff n * (qExpansion 1 g.toCuspForm).coeff m =
      ∑ d ∈ (n : ℕ).divisors, (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ N) d *
        (if d ∣ m then (d : ℂ) ^ (k - 1) *
          (qExpansion 1 g.toCuspForm).coeff (((n : ℕ) / d) * (m / d)) else 0) := by
  have h := qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0 n.ne_zero
    (⟨g.toEigenform.toCuspForm, g.toEigenform.mem_charSpace⟩ : cuspFormCharSpace k g.toEigenform.χ)
    m
  rw [g.toEigenform.isEigen, Submodule.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map _),
    PowerSeries.coeff_smul, smul_eq_mul, g.toEigenform_eigenvalue_eq_qExpansion_coeff] at h
  dsimp only at h
  rw [g.toEigenform_toCuspForm, g.toEigenform_χ] at h
  rw [h]
  simp only [mul_ite, mul_zero, ← sum_filter]
  have eq : (Nat.gcd m n).divisors = (n : ℕ).divisors.filter (fun d => d ∣ m) := by
    ext d
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, n.ne_zero, and_comm]
  refine sum_congr eq fun d hd => ?_
  rw [← eq] at hd
  obtain ⟨hm, hn⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
  have index : m * n / d ^ 2 = ((n : ℕ) / d) * (m / d) := by
    apply Nat.div_eq_of_eq_mul_left (pow_pos (Nat.pos_of_mem_divisors hd) _)
    calc
      m * n = (m / d * d) * ((n : ℕ) / d * d) := by rw [Nat.div_mul_cancel hm,
        Nat.div_mul_cancel hn]
      _ = _ := by ring
  rw [index, mul_assoc]

/-- The full Hecke eigenrelation on raw functions, in upper triangular coordinates. -/
theorem newform_sum_upperTri (g : Newform N k) (n : ℕ+) :
    (∑ d ∈ (n : ℕ).divisors, (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ N) d •
      (heckeSlashUpperTri k ((n : ℕ) / d) g.toCuspForm ∣[k]
        (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ))) =
      (qExpansion 1 g.toCuspForm).coeff n • (g.toCuspForm : ℍ → ℂ) := by
  funext τ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hs := hasSum_sum (s := (n : ℕ).divisors) (fun d hd =>
    (hasSum_scaled_upperTri g.toCuspForm
      (Nat.div_pos (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd) τ).mul_left
        ((MulChar.ofUnitHom g.χ : DirichletCharacter ℂ N) d))
  refine hs.unique ?_
  have ht := ModularForm.hasSum_qExpansion g.toCuspForm one_pos
    (one_mem_strictPeriods_Gamma1_map N) τ
  refine (ht.mul_left ((qExpansion 1 g.toCuspForm).coeff n)).congr_fun fun m => ?_
  rw [← mul_assoc, coefficient_formula, sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

end WeightTwoCusps.Eisenstein.CuspBasis.Search
