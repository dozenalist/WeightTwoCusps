module

public import Eisenstein.CuspProduct.Character
public import Eisenstein.CuspProduct.CharacterTactic
public import Eisenstein.CuspProduct.Corrected
public import Eisenstein.CuspProduct.Explicit
public import Eisenstein.CuspProduct.Support
public import Eisenstein.CuspProduct.Square
public import Eisenstein.CuspProduct.Vanishing

/-! # Constructing cuspidal products of explicit character Eisenstein series -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open UpperHalfPlane TauCeti.EisensteinSeries

namespace WeightTwoCusps.Eisenstein

variable {N k l : ℕ} [NeZero N]

/-- At each cusp, the finite support certificate tells us that one factor vanishes. -/
theorem constantTerms_disjoint_of_supports (a : CharIndex N k) (b : CharIndex N l)
    (hk : 3 ≤ (k : ℤ)) (hl : 3 ≤ (l : ℤ)) (hs : DisjointCuspSupports a b)
    (γ : SL(2, ℤ)) :
    ModularForm.constantTermAt γ (a.form hk) = 0 ∨
      ModularForm.constantTermAt γ (b.form hl) = 0 := by
  by_contra! h
  exact hs.not_both (γ 1 0).natAbs
    ⟨support_of_constantTermAt_ne_zero a hk γ h.1, support_of_constantTermAt_ne_zero b hl γ h.2⟩

/-- A sufficient test involving only divisors of the level and the two conductor pairs. -/
theorem product_mem_cuspFormSubmodule_of_supports (a : CharIndex N k) (b : CharIndex N l)
    (hk : 3 ≤ (k : ℤ)) (hl : 3 ≤ (l : ℤ)) (hs : DisjointCuspSupports a b) :
    (a.form hk).mul (b.form hl) ∈ ModularForm.cuspFormSubmodule _ _ :=
  (mul_mem_cuspFormSubmodule_iff _ _).mpr (constantTerms_disjoint_of_supports a b hk hl hs)

/-- Supply the all-cusp field of a bundled product using the constant terms of the two factors. -/
theorem product_zeroAt_of_disjoint_constants {Γ : Subgroup (GL (Fin 2) ℝ)}
    [Γ.HasDetOne] [Γ.IsArithmetic] {p q : ℤ} (f : ModularForm Γ p) (g : ModularForm Γ q)
    (h : ∀ γ : SL(2, ℤ), ModularForm.constantTermAt γ f = 0 ∨ ModularForm.constantTermAt γ g = 0) :
    ∀ {c : OnePoint ℝ}, IsCusp c Γ → c.IsZeroAt (⇑f * ⇑g) (p + q) :=
  (ModularForm.isCuspForm_iff _).mp ((mul_mem_cuspFormSubmodule_iff f g).mpr h)

/-- Certify that a product of indexed Eisenstein series vanishes at all cusps.
The finite calculation uses just the moduli and dilation parameters. -/
macro "eisenstein_cusp_product" : tactic => `(tactic| first
  | assumption
  | exact (mul_mem_cuspFormSubmodule_iff _ _).mpr (by assumption)
  | exact product_zeroAt_of_disjoint_constants _ _ (by assumption)
  | exact CharIndex.form_mem_modFormCharSpace _ _
  | exact index_square_not_cuspidal _ _
  | exact product_mem_cuspFormSubmodule_of_supports _ _ _ _ (by first | assumption | decide +kernel)
  | exact constantTerms_disjoint_of_supports _ _ _ _ (by first | assumption | decide +kernel)
  | exact constantTerms_disjoint_of_supports _ _ _ _ (by first | assumption | decide +kernel) _
  | exact (mul_mem_cuspFormSubmodule_iff _ _).mpr
      (corrected_charIndex_constants _ _ _ _ (by first | assumption | decide +kernel))
  | exact (mul_mem_cuspFormSubmodule_iff _ _).mpr
      (charIndex_corrected_constants _ _ _ _ (by first | assumption | decide +kernel))
  | exact product_zeroAt_of_disjoint_constants _ _ (by first
      | assumption
      | exact constantTerms_disjoint_of_supports _ _ _ _ (by first | assumption | decide +kernel)
      | exact corrected_charIndex_constants _ _ _ _ (by first | assumption | decide +kernel)
      | exact charIndex_corrected_constants _ _ _ _ (by first | assumption | decide +kernel))
  | decide +kernel)

/-- Construct the cusp product directly from two bundled modular forms.
Local eigencharacter proofs and all-cusp certificates also work at weights one and two. -/
def cuspProductOfForms {p q : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma1 N) p)
    (g : ModularForm (CongruenceSubgroup.Gamma1 N) q) (χ ψ : DirichletCharacter ℂ N)
    (hf : f ∈ modFormCharSpace p χ.toUnitHom := by first
      | assumption
      | rw [indexCharacter_toUnitHom]; exact CharIndex.form_mem_modFormCharSpace _ _)
    (hg : g ∈ modFormCharSpace q ψ.toUnitHom := by first
      | assumption
      | rw [indexCharacter_toUnitHom]; exact CharIndex.form_mem_modFormCharSpace _ _)
    (hcusp : f.mul g ∈ ModularForm.cuspFormSubmodule _ _ := by eisenstein_cusp_product) :
    cuspFormsWithCharacter (p + q) (χ * ψ) :=
  cuspProductOfCharacter f g χ ψ hf hg ((ModularForm.isCuspForm_iff _).mp hcusp)

/-- Multiply two indexed Eisenstein series as a cusp form of weight `k + l`,
at level `N`, with the product nebentypus. For explicit indices Lean computes the
cusp certificate. A separate proof of cuspidality can also be supplied as `hcusp`. -/
def productCuspForm (a : CharIndex N k) (b : CharIndex N l)
    (hk : 3 ≤ (k : ℤ) := by decide) (hl : 3 ≤ (l : ℤ) := by decide)
    (hcusp : (a.form hk).mul (b.form hl) ∈ ModularForm.cuspFormSubmodule _ _ := by
      eisenstein_cusp_product) :
    cuspFormsWithCharacter ((k : ℤ) + (l : ℤ)) (indexCharacter a * indexCharacter b) :=
  cuspProductOfForms (a.form hk) (b.form hl) (indexCharacter a) (indexCharacter b) (hcusp := hcusp)

@[simp] theorem productCuspForm_apply (a : CharIndex N k) (b : CharIndex N l)
    (hk hl hcusp) (z : ℍ) :
    (productCuspForm a b hk hl hcusp).1 z = a.form hk z * b.form hl z := rfl

/-- Use a specified target character once it has been identified with the product character. -/
def productCuspFormAtCharacter (a : CharIndex N k) (b : CharIndex N l) (χ : DirichletCharacter ℂ N)
    (hχ : indexCharacter a * indexCharacter b = χ := by eisenstein_product_character)
    (hk : 3 ≤ (k : ℤ) := by decide) (hl : 3 ≤ (l : ℤ) := by decide)
    (hcusp : (a.form hk).mul (b.form hl) ∈ ModularForm.cuspFormSubmodule _ _ := by
      eisenstein_cusp_product) : cuspFormsWithCharacter ((k : ℤ) + (l : ℤ)) χ :=
  ⟨(productCuspForm a b hk hl hcusp).1, hχ ▸ (productCuspForm a b hk hl hcusp).2⟩

@[simp] theorem productCuspFormAtCharacter_apply (a : CharIndex N k) (b : CharIndex N l)
    (χ hχ hk hl hcusp) (z : ℍ) :
    (productCuspFormAtCharacter a b χ hχ hk hl hcusp).1 z = a.form hk z * b.form hl z := rfl

/-- Multiply the corrected weight-two form `E₂(z) - t E₂(tz)` by an indexed
Eisenstein series on the common level. The correction has trivial character. -/
def correctedProductCuspForm (t : ℕ) [NeZero t] (a : CharIndex N k)
    (ht : t ∣ N := by decide) (hk : 3 ≤ (k : ℤ) := by decide)
    (hcusp : (correctedE2AtGamma1 N t ht).mul (a.form hk) ∈ ModularForm.cuspFormSubmodule _ _ := by
      eisenstein_cusp_product) :
    cuspFormsWithCharacter (2 + (k : ℤ)) (indexCharacter a) := by
  let F := cuspProductOfUnitCharacters (correctedE2AtGamma1 N t ht) (a.form hk)
    1 a.nebentypus (correctedE2AtGamma1_mem_charSpace t ht) (a.form_mem_modFormCharSpace hk)
    ((ModularForm.isCuspForm_iff _).mp hcusp)
  exact ⟨F.1, by simpa only [cuspFormsWithCharacter, indexCharacter_toUnitHom, one_mul] using F.2⟩

@[simp] theorem correctedProductCuspForm_apply (t : ℕ) [NeZero t] (a : CharIndex N k)
    (ht hk hcusp) (z : ℍ) :
    (correctedProductCuspForm t a ht hk hcusp).1 z = correctedE2 t z * a.form hk z := rfl

end WeightTwoCusps.Eisenstein
