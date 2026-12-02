module

public import Dimension.Character.Space

/-! # Character of a cuspidal product on Γ₁(N) -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open UpperHalfPlane CongruenceSubgroup

namespace WeightTwoCusps.Eisenstein

variable {N : ℕ} {k l : ℤ}

/-- Multiplication adds the weights and multiplies the diamond eigencharacters. -/
theorem mul_mem_modFormCharSpace
    {f : ModularForm (Gamma1 N) k} {g : ModularForm (Gamma1 N) l}
    {χ ψ : (ZMod N)ˣ →* ℂˣ} (hf : f ∈ modFormCharSpace k χ)
    (hg : g ∈ modFormCharSpace l ψ) :
    f.mul g ∈ modFormCharSpace (k + l) (χ * ψ) := by
  apply (mem_modFormCharSpace_iff_nebentypus ..).2
  intro γ
  change ((⇑f * ⇑g : ℍ → ℂ) ∣[k + l] (γ : SL(2, ℤ))) = _
  rw [ModularForm.mul_slash_SL2]
  have hfγ := (mem_modFormCharSpace_iff_nebentypus k χ f).1 hf γ
  have hgγ := (mem_modFormCharSpace_iff_nebentypus l ψ g).1 hg γ
  change (⇑f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)))) *
    (⇑g ∣[l] (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)))) = _
  rw [hfγ, hgγ]
  ext z
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, MonoidHom.mul_apply,
    Units.val_mul, ModularForm.coe_mul, Pi.mul_apply]
  ring

/-- Package a product which vanishes at all cusps with its character on units. -/
def cuspProductOfUnitCharacters (f : ModularForm (Gamma1 N) k) (g : ModularForm (Gamma1 N) l)
    (χ ψ : (ZMod N)ˣ →* ℂˣ) (hf : f ∈ modFormCharSpace k χ)
    (hg : g ∈ modFormCharSpace l ψ)
    (hzero : ∀ {c : OnePoint ℝ}, IsCusp c (Gamma1 N) →
      c.IsZeroAt (⇑f * ⇑g) (k + l)) : cuspFormCharSpace (k + l) (χ * ψ) := by
  let F : CuspForm (Gamma1 N) (k + l) :=
    { (f.mul g).toSlashInvariantForm with
      holo' := (f.mul g).holo'
      zero_at_cusps' := hzero }
  refine ⟨F, (coe_mem_modFormCharSpace_iff _ _ F).mp ?_⟩
  exact mul_mem_modFormCharSpace hf hg

/-- The product as a member of the project's cusp space with Dirichlet character. -/
def cuspProductOfCharacter (f : ModularForm (Gamma1 N) k) (g : ModularForm (Gamma1 N) l)
    (χ ψ : DirichletCharacter ℂ N) (hf : f ∈ modFormCharSpace k χ.toUnitHom)
    (hg : g ∈ modFormCharSpace l ψ.toUnitHom)
    (hzero : ∀ {c : OnePoint ℝ}, IsCusp c (Gamma1 N) →
      c.IsZeroAt (⇑f * ⇑g) (k + l)) : cuspFormsWithCharacter (k + l) (χ * ψ) := by
  let F := cuspProductOfUnitCharacters f g χ.toUnitHom ψ.toUnitHom hf hg hzero
  refine ⟨F.val, ?_⟩
  have hχ : (χ * ψ).toUnitHom = χ.toUnitHom * ψ.toUnitHom := by
    apply MonoidHom.ext
    intro d
    apply Units.ext
    rfl
  change F.val ∈ cuspFormCharSpace (k + l) (χ * ψ).toUnitHom
  rw [hχ]
  exact F.property

@[simp] theorem cuspProductOfCharacter_apply
    (f : ModularForm (Gamma1 N) k) (g : ModularForm (Gamma1 N) l)
    (χ ψ : DirichletCharacter ℂ N) (hf hg hzero) (z : ℍ) :
    (cuspProductOfCharacter f g χ ψ hf hg hzero).val z = f z * g z := rfl

/-- A cuspidal product of known character belongs to a specified character space
exactly when it vanishes identically or the characters agree. -/
theorem mem_cuspFormsWithCharacter_iff_zero_or_eq
    {F : CuspForm (Gamma1 N) k} {χ : DirichletCharacter ℂ N}
    (hF : F ∈ cuspFormsWithCharacter k χ) (θ : DirichletCharacter ℂ N) :
    F ∈ cuspFormsWithCharacter k θ ↔ F = 0 ∨ χ = θ := by
  constructor
  · intro hθ
    by_cases h0 : F = 0
    · exact Or.inl h0
    · right
      have he : χ.toUnitHom = θ.toUnitHom :=
        eq_of_mem_cuspFormCharSpace_of_ne_zero hF hθ h0
      exact MulChar.ext fun d ↦ congrArg (fun h : (ZMod N)ˣ →* ℂˣ ↦ (h d : ℂ)) he
  · rintro (rfl | rfl)
    · exact Submodule.zero_mem _
    · exact hF

end WeightTwoCusps.Eisenstein
