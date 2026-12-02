module

public import Eisenstein.CuspProduct.Vanishing
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Span

/-! # Squares of nonzero Eisenstein eigenseries -/

public section

open scoped MatrixGroups
open ModularForm CongruenceSubgroup TauCeti.EisensteinSeries

namespace WeightTwoCusps.Eisenstein

/-- A modular form and its square vanish at exactly the same cusps. -/
theorem square_mem_cuspFormSubmodule_iff {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetOne] [Γ.IsArithmetic] {k : ℤ} (f : ModularForm Γ k) :
    f.mul f ∈ cuspFormSubmodule Γ (k + k) ↔ f ∈ cuspFormSubmodule Γ k := by
  rw [mul_mem_cuspFormSubmodule_iff, mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  simp only [or_self]

/-- An indexed normalized Eisenstein series is nonzero and lies in the
Eisenstein subspace. Consequently its square cannot be cuspidal. -/
theorem index_square_not_cuspidal {N k : ℕ} [NeZero N] (a : CharIndex N k) (hk : 3 ≤ (k : ℤ)) :
    (a.form hk).mul (a.form hk) ∉ cuspFormSubmodule _ _ := by
  intro h
  exact a.form_ne_zero hk <| (Submodule.disjoint_def.mp
    (disjoint_congruenceEisensteinSubspace_cuspFormSubmodule (Gamma_le_Gamma1 N) hk))
    _ (a.form_mem_congruenceEisensteinSubspace hk) ((square_mem_cuspFormSubmodule_iff _).mp h)

end WeightTwoCusps.Eisenstein
