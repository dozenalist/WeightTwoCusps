module

public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm

/-! # Constant terms and cuspidality of products -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open Filter UpperHalfPlane ModularForm

namespace WeightTwoCusps.Eisenstein

variable {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] [Γ.IsArithmetic]
variable {k l : ℤ}

/-- At every cusp the constant term of a product is the product of the two constant terms. -/
theorem constantTermAt_mul (γ : SL(2, ℤ)) (f : ModularForm Γ k) (g : ModularForm Γ l) :
    constantTermAt γ (f.mul g) = constantTermAt γ f * constantTermAt γ g := by
  apply tendsto_nhds_unique (tendsto_translate_constantTermAt γ (f.mul g))
  rw [coe_translate, coe_mul]
  change Tendsto ((⇑f * ⇑g) ∣[k + l] γ) atImInfty _
  rw [mul_slash_SL2]
  simpa only [SL_slash, Pi.mul_def, coe_translate] using!
    (tendsto_translate_constantTermAt γ f).mul (tendsto_translate_constantTermAt γ g)

/-- Two modular forms have cuspidal product exactly when every cusp is a zero of
at least one factor. The choice of factor may depend on the cusp. -/
theorem mul_mem_cuspFormSubmodule_iff (f : ModularForm Γ k) (g : ModularForm Γ l) :
    f.mul g ∈ cuspFormSubmodule Γ (k + l) ↔
      ∀ γ : SL(2, ℤ), constantTermAt γ f = 0 ∨ constantTermAt γ g = 0 := by
  simp only [mem_cuspFormSubmodule_iff_constantTermAt_eq_zero, constantTermAt_mul, mul_eq_zero]

/-- A common nonvanishing cusp rules out cuspidality. -/
theorem mul_not_mem_cuspFormSubmodule (f : ModularForm Γ k) (g : ModularForm Γ l)
    (γ : SL(2, ℤ)) (hf : constantTermAt γ f ≠ 0) (hg : constantTermAt γ g ≠ 0) :
    f.mul g ∉ cuspFormSubmodule Γ (k + l) := fun h ↦
  ((mul_mem_cuspFormSubmodule_iff f g).mp h γ).elim hf hg

end WeightTwoCusps.Eisenstein
