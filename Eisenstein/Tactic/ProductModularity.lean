module

public import Dimension.Character.Formula
public import Eisenstein.ProductBasisForm
public meta import Mathlib.Tactic.NormNum

/-! # Modularity certificates for Eisenstein product expressions

An ordinary character Eisenstein factor of weight at least three has a bundled
level-raised realization. The conductor-one correction in weight two is a form on
`Γ₀(t)`. Restriction puts both constructions on the same `Γ₁(N)` before taking
products and finite linear combinations.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane

/-- A bundled modular form of this weight and level has exactly the given values. -/
def IsLevelModular (N k : ℕ) (F : ℍ → ℂ) : Prop :=
  ∃ f : ModularForm ((Gamma1 N).map (mapGL ℝ)) (k : ℤ), ⇑f = F

/-- Kernel tables certify primitivity by ruling out all proper divisors of the level. -/
theorem primitive_of_kernel {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (h : ∀ d ∈ N.properDivisors,
      CharacterDimension.trivialOnReductionKernel K.contains d = false) : χ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  by_contra hn
  have hd := χ.conductor_dvd_level
  have hlt := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos N) hd) hn
  exact Bool.noConfusion ((h _ (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)).symm.trans
    ((CharacterDimension.trivialOnReductionKernel_iff K hd).mpr dvd_rfl))

theorem isLevelModular_factor {N u v : ℕ} [NeZero N] [NeZero u] [NeZero v] (k : ℕ+)
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u) (t : ℕ+)
    (hk : 3 ≤ ((k : ℕ) : ℤ)) (hd : (t : ℕ) * (u * v) ∣ N)
    (hpar : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ)) (hα : α.IsPrimitive) :
    IsLevelModular N k (productFactor k α β t) :=
  ⟨_, (productFactor_eq_raised k α β t hk hd hpar hα).symm⟩

theorem isLevelModular_corrected {N : ℕ} (α β : DirichletCharacter ℂ 1)
    (t : ℕ+) (hd : (t : ℕ) ∣ N) : IsLevelModular N 2 (productFactor 2 α β t) := by
  let inc := (Gamma1_map_le_Gamma0_map N).trans
    (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd hd))
  let f := ModularForm.restrict inc (TauCeti.EisensteinSeries.correctedE2 (t : ℕ))
  refine ⟨(-1 / 24 : ℂ) • f, ?_⟩
  simp [productFactor, f, FunLike.coe_smul, ModularForm.coe_restrict]

theorem isLevelModular_mul {N k l : ℕ} {F G : ℍ → ℂ}
    (hF : IsLevelModular N k F) (hG : IsLevelModular N l G) :
    IsLevelModular N (k + l) (F * G) := by
  obtain ⟨f, rfl⟩ := hF
  obtain ⟨g, rfl⟩ := hG
  rw [IsLevelModular, Nat.cast_add]
  exact ⟨f.mul g, ModularForm.coe_mul ..⟩

theorem isLevelModular_factorPair {N w u v r s : ℕ}
    [NeZero u] [NeZero v] [NeZero r] [NeZero s] {k l t d : ℕ+}
    {α : DirichletCharacter ℂ v} {β : DirichletCharacter ℂ u}
    {γ : DirichletCharacter ℂ s} {δ : DirichletCharacter ℂ r}
    (hw : (k : ℕ) + (l : ℕ) = w)
    (hF : IsLevelModular N k (productFactor k α β t))
    (hG : IsLevelModular N l (productFactor l γ δ d)) :
    IsLevelModular N w
      (productColumn w 1 (productFactor k α β t) (productFactor l γ δ d)) := by
  subst w
  rw [productColumn_one]
  exact isLevelModular_mul hF hG

/-- A literal GP coordinate column becomes a single modular form on the common level. -/
theorem isLevelModular_combination {N k : ℕ} (terms : List (ℂ × (ℍ → ℂ)))
    (h : ∀ t ∈ terms, IsLevelModular N k t.2) :
    IsLevelModular N k (productCombination terms) := by
  induction terms with
  | nil => exact ⟨0, rfl⟩
  | cons t ts ih =>
    obtain ⟨f, hf⟩ := h t List.mem_cons_self
    obtain ⟨g, hg⟩ := ih fun t' ht ↦ h t' (List.mem_cons_of_mem _ ht)
    refine ⟨t.1 • f + g, ?_⟩
    change ⇑(t.1 • f + g) = t.1 • t.2 + productCombination ts
    rw [FunLike.coe_add, FunLike.coe_smul, hf, hg]

end WeightTwoCusps.Eisenstein

end

public meta section

open Lean.Parser.Tactic

namespace WeightTwoCusps.Eisenstein

/-- Supply the parity evaluations and primitive characters used by a concrete factor. -/
syntax "eisenstein_factor_modular" " [" ((simpStar <|> simpErase <|> simpLemma),*,?) "]" : tactic
macro_rules
  | `(tactic| eisenstein_factor_modular [$facts,*]) => `(tactic| first
    | exact isLevelModular_corrected _ _ _ (by decide)
    | exact isLevelModular_factor _ _ _ _ (by decide) (by decide)
        (by simp only [MulChar.one_apply isUnit_one.neg, $facts,*] <;> norm_num)
        (by first | exact DirichletCharacter.isPrimitive_one_level_one | simp only [$facts,*]))

/-- Certify both factors of an ordinary column on the target level and multiply the forms. -/
syntax "eisenstein_product_modular" " [" ((simpStar <|> simpErase <|> simpLemma),*,?) "]" : tactic
macro_rules
  | `(tactic| eisenstein_product_modular [$facts,*]) => `(tactic| (
    apply isLevelModular_factorPair (by decide)
    all_goals eisenstein_factor_modular [$facts,*]))

/-- Certify a coordinate column from the modularity theorem for each product it uses. -/
syntax "eisenstein_combination_modular" " ["
  ((simpStar <|> simpErase <|> simpLemma),*,?) "]" : tactic
macro_rules
  | `(tactic| eisenstein_combination_modular [$facts,*]) => `(tactic| (
    apply isLevelModular_combination
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      $facts,*]))

end WeightTwoCusps.Eisenstein
