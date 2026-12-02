module

public import Eisenstein.Tactic.CuspProduct
public import Eisenstein.Tactic.Coefficient
public meta import Lean.Elab.Tactic

/-! # Cuspidal linear combinations of Eisenstein products -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup TauCeti.EisensteinSeries

namespace WeightTwoCusps.Eisenstein

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- The modular realization of a GP coordinate column. Each term can have a different
split of the total weight. -/
def modularProductSum (terms : List (ℂ × ModularForm (Gamma1 N) k)) :
    ModularForm (Gamma1 N) k :=
  (terms.map fun t ↦ t.1 • t.2).sum

omit [NeZero N] in
theorem modularProductSum_mem (χ : DirichletCharacter ℂ N)
    (ts : List (ℂ × ModularForm (Gamma1 N) k))
    (h : ∀ t ∈ ts, t.2 ∈ modFormCharSpace k χ.toUnitHom) :
    modularProductSum ts ∈ modFormCharSpace k χ.toUnitHom := by
  induction ts with
  | nil => exact Submodule.zero_mem _
  | cons t ts ih =>
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (h t List.mem_cons_self))
      (ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu))

theorem indexedProduct_mem_character {p q : ℕ} (a : CharIndex N p) (b : CharIndex N q)
    (hp hq) (χ : DirichletCharacter ℂ N) (h : indexCharacter a * indexCharacter b = χ) :
    (a.form hp).mul (b.form hq) ∈ modFormCharSpace _ χ.toUnitHom := by
  subst χ
  have he : (indexCharacter a * indexCharacter b).toUnitHom = a.nebentypus * b.nebentypus := by
    rw [← indexCharacter_toUnitHom, ← indexCharacter_toUnitHom]
    ext u
    rfl
  rw [he]
  exact mul_mem_modFormCharSpace (a.form_mem_modFormCharSpace hp) (b.form_mem_modFormCharSpace hq)

theorem levelOne_mem_character (f : ModularForm (Gamma1 1) k) (χ : DirichletCharacter ℂ 1) :
    f ∈ modFormCharSpace k χ.toUnitHom := by
  have he : χ.toUnitHom = 1 := Subsingleton.elim _ _
  rw [he, TauCeti.mem_modFormCharSpace_one_iff]
  rintro γ ⟨g, _, rfl⟩
  apply f.slash_action_eq'
  rw [TauCeti.Gamma1_one_map_eq_SL]
  exact ⟨g, rfl⟩

theorem constantTermAt_levelOne (γ : SL(2, ℤ)) (f : ModularForm (Gamma1 1) k) :
    ModularForm.constantTermAt γ f = (qExpansion 1 f).coeff 0 := by
  have hγ : mapGL ℝ γ ∈ (Gamma1 1).map (mapGL ℝ) := by
    rw [TauCeti.Gamma1_one_map_eq_SL]
    exact ⟨γ, rfl⟩
  rw [ModularForm.constantTermAt_eq_valueAtInfty, ModularForm.coe_translate,
    SlashInvariantFormClass.slash_action_eq f _ hγ, qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map 1))
      (SlashInvariantFormClass.periodic_comp_ofComplex f
        (TauCeti.one_mem_strictPeriods_Gamma1_map 1))]

theorem constantTermAt_mul_of_disjoint {p q : ℤ} (γ : SL(2, ℤ))
    (f : ModularForm (Gamma1 N) p) (g : ModularForm (Gamma1 N) q)
    (h : ModularForm.constantTermAt γ f = 0 ∨ ModularForm.constantTermAt γ g = 0) :
    ModularForm.constantTermAt γ (f.mul g) = 0 := by
  rw [constantTermAt_mul, mul_eq_zero]
  exact h

open Lean Elab Tactic in
/-- Specialize the product lemmas at the two visible factors. The ambient weight in a
generated list is typically a numeral, from which unification cannot infer a weight split. -/
elab "eisenstein_pair_character" : tactic => withMainContext do
  let goal ← getMainTarget
  let some prod := goal.find? (·.isAppOfArity ``ModularForm.mul 6)
    | throwError "expected a modular-form product"
  let_expr CharIndex.form _ _ a _ _ := prod.appFn!.appArg! | throwError "expected an indexed left factor"
  let_expr CharIndex.form _ _ b _ _ := prod.appArg! | throwError "expected an indexed right factor"
  evalTactic (← `(tactic| apply indexedProduct_mem_character $(← Term.exprToSyntax a)
    $(← Term.exprToSyntax b) <;> eisenstein_product_character))

open Lean Elab Tactic in
/-- Rewrite a product at its own cusp, using a support proof when available. -/
elab "eisenstein_expand_pair_constant" : tactic => withMainContext do
  let goal ← getMainTarget
  let some (.app (.app _ ct) prod) := goal.find? (fun
    | .app (.app _ ct) prod => ct.isAppOf ``ModularForm.constantTermAt && prod.isAppOf ``ModularForm.mul
    | _ => false)
    | throwError "expected the constant term of a product"
  let γ ← Term.exprToSyntax ct.appArg!
  let left := prod.appFn!.appArg!
  let right := prod.appArg!
  let f ← Term.exprToSyntax left
  let g ← Term.exprToSyntax right
  -- The finite support tests apply to indexed series and corrected E₂.
  -- For other factors use the product identity directly.
  let supports (e : Expr) := e.isAppOf ``CharIndex.form || e.isAppOf ``correctedE2AtGamma1
  unless supports left && supports right do
    evalTactic (← `(tactic| rw [constantTermAt_mul $γ $f $g]))
    return
  evalTactic (← `(tactic| first
    | rw [constantTermAt_mul_of_disjoint $γ $f $g (by eisenstein_cusp_product)]
    | rw [constantTermAt_mul $γ $f $g]))

/-- Check the character of each product on the common level, then use linearity. -/
macro "eisenstein_sum_character" : tactic => `(tactic| first
  | assumption
  | exact levelOne_mem_character _ _
  | (apply modularProductSum_mem
     simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
       Prod.snd]
     repeat' apply And.intro
     all_goals first
       | assumption
       | exact True.intro
       | eisenstein_pair_character
       | exact mul_mem_modFormCharSpace (by assumption) (by assumption)))

/-- Expand a whole column by linearity before testing vanishing. Local constant-term
formulas may depend on the cusp representative. At level one only degree zero is needed. -/
macro "eisenstein_sum_cuspidal" : tactic => `(tactic| first
  | assumption
  | (intro γ
     simp only [modularProductSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
       map_add, map_smul, map_zero, smul_eq_mul, add_zero, Prod.fst, Prod.snd]
     all_goals repeat eisenstein_expand_pair_constant
     all_goals try simp only [constantTermAt_mul, *]
     all_goals first | (simp only [constantTermAt_levelOne]; eisenstein_coeff) | (ring <;> done)
     done))

/-- Bundle a weighted sum of modular products in the specified character space.
The certificate tests cancellation of the sum at every cusp. -/
def cuspFormOfProductSum (χ : DirichletCharacter ℂ N)
    (terms : List (ℂ × ModularForm (Gamma1 N) k))
    (hχ : modularProductSum terms ∈ modFormCharSpace k χ.toUnitHom := by eisenstein_sum_character)
    (hc : ∀ γ : SL(2, ℤ), ModularForm.constantTermAt γ (modularProductSum terms) = 0 := by
      eisenstein_sum_cuspidal) : cuspFormsWithCharacter k χ := by
  let f := modularProductSum terms
  let F : CuspForm (Gamma1 N) k :=
    { f.toSlashInvariantForm with
      holo' := f.holo'
      zero_at_cusps' := (ModularForm.isCuspForm_iff f).mp
        ((ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero f).mpr hc) }
  exact ⟨F, (coe_mem_modFormCharSpace_iff _ _ F).mp hχ⟩

@[simp] theorem cuspFormOfProductSum_coe (χ : DirichletCharacter ℂ N)
    (ts : List (ℂ × ModularForm (Gamma1 N) k)) (hχ hc) :
    ((cuspFormOfProductSum χ ts hχ hc).val : ℍ → ℂ) =
      productCombination (ts.map fun t ↦ (t.1, (t.2 : ℍ → ℂ))) := by
  change ⇑(modularProductSum ts) = _
  clear hχ hc
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change ⇑(t.1 • t.2 + modularProductSum ts) = t.1 • ⇑t.2 + _
    rw [FunLike.coe_add, FunLike.coe_smul, ih]
    rfl

end WeightTwoCusps.Eisenstein
