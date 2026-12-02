module

public import Eisenstein.CuspBasis.DisjointProducts

/-! # Cancellation between products with character Eisenstein factors

At a cusp of denominator divisor `d`, a character factor has zero constant
outside its denominator support. On that support we retain the actual constant
as a symbol. Repeated occurrences of the same factor can then cancel without
evaluating any Gauss sums.
-/

@[expose] public noncomputable section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.Eisenstein

variable {N : ℕ} [NeZero N] {k l : ℤ} {χ ψ : DirichletCharacter ℂ N}

/-- A modular realization and its constant at the cusp matrix `γ`, expressed
using the denominator divisor as a separate argument for finite case analysis. -/
def CharacterBoundary (N : ℕ) [NeZero N] (k : ℤ) (χ : DirichletCharacter ℂ N)
    (F : ℍ → ℂ) (b : ℕ → SL(2, ℤ) → ℂ) : Prop :=
  ∃ f : modFormCharSpace k χ.toUnitHom, ⇑f.val = F ∧
    ∀ γ, ModularForm.constantTermAt γ f.val = b ((γ 1 0).natAbs.gcd N) γ

theorem characterBoundaryFactor {u v : ℕ} [NeZero u] [NeZero v] (k t : ℕ+)
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u)
    (hk : 3 ≤ ((k : ℕ) : ℤ)) (ha : α.IsPrimitive) (hb : β.IsPrimitive)
    (hp : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ)) (hd : (t : ℕ) * (u * v) ∣ N) :
    let a := factorIndex N k t α β ha hb hp hd
    CharacterBoundary N (k : ℕ) (indexCharacter a) (productFactor k α β t)
      (fun d γ ↦ if AllowsDenominator a d then
        ModularForm.constantTermAt γ (a.form hk) else 0) := by
  let a := factorIndex N k t α β ha hb hp hd
  refine ⟨⟨a.form hk, by rw [indexCharacter_toUnitHom]; exact a.form_mem_modFormCharSpace hk⟩,
    ?_, fun γ ↦ ?_⟩
  · change ⇑(a.form hk) = _
    rw [CharIndex.form_def]
    exact (productFactor_eq_raised k α β t hk hd hp ha).symm
  · change ModularForm.constantTermAt γ (a.form hk) =
      if AllowsDenominator a ((γ 1 0).natAbs.gcd N) then _ else _
    split_ifs with h
    · rfl
    · by_contra hn
      exact h (allowsDenominator_gcd_level a (support_of_constantTermAt_ne_zero a hk γ hn))

theorem characterBoundaryProduct {w : ℕ} {θ : DirichletCharacter ℂ N} {F G : ℍ → ℂ}
    {b c : ℕ → SL(2, ℤ) → ℂ} (hw : k + l = w)
    (hf : CharacterBoundary N k χ F b) (hg : CharacterBoundary N l ψ G c)
    (hχ : χ * ψ = θ) :
    CharacterBoundary N w θ (productColumn w 1 F G) (fun d γ ↦ b d γ * c d γ) := by
  obtain ⟨f, rfl, hb⟩ := hf
  obtain ⟨g, rfl, hc⟩ := hg
  subst θ
  rw [productColumn_one, ← hw]
  have he : (χ * ψ).toUnitHom = χ.toUnitHom * ψ.toUnitHom := by ext; rfl
  exact ⟨⟨f.val.mul g.val, he ▸ mul_mem_modFormCharSpace f.property g.property⟩,
    ModularForm.coe_mul .., fun γ ↦ by dsimp only; rw [constantTermAt_mul, hb, hc]⟩

theorem characterBoundaryNil :
    CharacterBoundary N k χ (productCombination []) (fun _ _ ↦ 0) :=
  ⟨0, rfl, fun _ ↦ map_zero _⟩

theorem characterBoundaryCons {F : ℍ → ℂ} {s : ℂ} {ts : List (ℂ × (ℍ → ℂ))}
    {b c : ℕ → SL(2, ℤ) → ℂ} (hf : CharacterBoundary N k χ F b)
    (hrest : CharacterBoundary N k χ (productCombination ts) c) :
    CharacterBoundary N k χ (productCombination ((s,F) :: ts))
      (fun d γ ↦ s * b d γ + c d γ) := by
  obtain ⟨f, rfl, hb⟩ := hf
  obtain ⟨g, hg, hc⟩ := hrest
  refine ⟨s • f + g, ?_, fun γ ↦ ?_⟩
  · change ⇑(s • f.val + g.val) = s • ⇑f.val + productCombination ts
    rw [FunLike.coe_add, FunLike.coe_smul, hg]
  · change ModularForm.constantTermAt γ (s • f.val + g.val) = _
    rw [map_add, map_smul, smul_eq_mul, hb, hc]

/-- Certify the exact function represented by a GP vector by cancelling its
symbolic boundary expression at every denominator divisor. -/
theorem characterBoundaryMember {F : ℍ → ℂ} {b : ℕ → SL(2, ℤ) → ℂ}
    (h : CharacterBoundary N k χ F b) (hc : ∀ d ∈ N.divisors, ∀ γ, b d γ = 0) :
    ∃ f : cuspFormsWithCharacter k χ, (f.val : ℍ → ℂ) = F := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨g, hg⟩ :=
    (TauCeti.mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero f).mpr
      (fun γ ↦ (hb γ).trans (hc _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., NeZero.ne N⟩) γ))
  refine ⟨g, ?_⟩
  simpa only [coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] using
    (congrArg (fun z : modFormCharSpace k χ.toUnitHom ↦ (z.val : ℍ → ℂ)) hg).trans hf

end WeightTwoCusps.Eisenstein
