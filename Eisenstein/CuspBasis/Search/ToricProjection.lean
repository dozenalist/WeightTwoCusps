module

public import Eisenstein.CuspProduct.Character
public import TauCeti.NumberTheory.ModularForms.CharacterDecomp

/-! Passing a spanning statement on `Γ₁(N)` to an individual nebentypus.
The ordinary generators consist of single weight-`k` series and products
whose weights add to `k` and whose diamond characters multiply to the target. -/

public noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N : ℕ}
local notation "Char" => ((ZMod N)ˣ →* ℂˣ)
local notation "Forms" => ModularForm (Subgroup.map (mapGL ℝ) (Gamma1 N))

/-- Intersecting the span of character-homogeneous generators with a diamond
eigenspace keeps precisely the generators in that character. -/
theorem inf_character_span {k : ℤ} (G : Char → Set (Forms k))
    (eigen : ∀ χ, G χ ⊆ modFormCharSpace k χ) (χ : Char) :
    Submodule.span ℂ (⋃ η, G η) ⊓ modFormCharSpace k χ = Submodule.span ℂ (G χ) := by
  let Q := Submodule.span ℂ (G χ)
  let R := ⨆ (η : Char) (_ : η ≠ χ), modFormCharSpace k η
  have hQ : Q ≤ modFormCharSpace k χ := Submodule.span_le.mpr (eigen χ)
  have hR : Disjoint R (modFormCharSpace k χ) := ((iSupIndep_modFormCharSpace k) χ).symm
  have split : Submodule.span ℂ (⋃ η, G η) ≤ Q ⊔ R := by
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨η, hη⟩ := Set.mem_iUnion.mp hf
    by_cases he : η = χ
    · exact (le_sup_left : Q ≤ Q ⊔ R) (Submodule.subset_span (he ▸ hη))
    · have hle : modFormCharSpace k η ≤ R := le_iSup₂_of_le η he le_rfl
      exact (le_sup_right : R ≤ Q ⊔ R) (hle (eigen η hη))
  refine le_antisymm ((inf_le_inf_right _ split).trans ?_) (le_inf ?_ hQ)
  · rw [sup_inf_assoc_of_le R hQ, hR.eq_bot, sup_bot_eq]
  · exact Submodule.span_mono (Set.subset_iUnion G χ)

/-- Ordinary single series and two-factor products, classified by the
character of the single series or the product of the two factor characters. -/
def singleProductGenerators (E : ∀ w : ℤ, Char → Set (Forms w)) (k : ℤ) (χ : Char) :
    Set (Forms k) :=
  E k χ ∪ {F | ∃ (w v : ℤ) (weights : w + v = k) (α β : Char), α * β = χ ∧
    0 < w ∧ 0 < v ∧ ∃ f ∈ E w α, ∃ g ∈ E v β, (weights ▸ f.mul g) = F}

private def ordinaryMul (w v : ℤ) : Forms w →ₗ[ℂ] Forms v →ₗ[ℂ] Forms (w + v) := by
  apply LinearMap.mk₂ ℂ ModularForm.mul <;> intros <;> ext z <;>
    simp [ModularForm.coe_mul, add_mul, mul_add, mul_assoc, mul_left_comm]

/-- If the two factors of a toric product expand in the indicated
character-Eisenstein families, bilinearity supplies an ordinary expansion
of their product in the combined weight. -/
theorem mul_mem_singleProduct_span (E : ∀ w : ℤ, Char → Set (Forms w))
    {w v : ℤ} (hw : 0 < w) (hv : 0 < v) (f : Forms w) (g : Forms v)
    (hf : f ∈ Submodule.span ℂ (⋃ η, E w η)) (hg : g ∈ Submodule.span ℂ (⋃ η, E v η)) :
    f.mul g ∈ Submodule.span ℂ (⋃ η, singleProductGenerators E (w + v) η) := by
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (ordinaryMul w v) ?_ f g hf hg
  intro x hx y hy
  obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hx
  obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp hy
  apply Submodule.subset_span
  exact Set.mem_iUnion.mpr ⟨α * β, Or.inr ⟨w, v, rfl, α, β, rfl, hw, hv, x, hα, y, hβ, rfl⟩⟩

/-- Project single series and ordinary products to the requested character
without changing the levels of either factor. -/
theorem inf_singleProduct_span (E : ∀ w : ℤ, Char → Set (Forms w))
    (eigen : ∀ w χ, E w χ ⊆ modFormCharSpace w χ) (k : ℤ) (χ : Char) :
    Submodule.span ℂ (⋃ η, singleProductGenerators E k η) ⊓ modFormCharSpace k χ =
      Submodule.span ℂ (singleProductGenerators E k χ) := by
  apply inf_character_span
  intro η F hF
  rcases hF with h | ⟨w, v, rfl, α, β, rfl, _, _, f, hf, g, hg, rfl⟩
  · exact eigen k η h
  · exact mul_mem_modFormCharSpace (eigen w α hf) (eigen v β hg)

/-- A global ordinary expansion of a cusp form gives an expansion using only
the singles and complementary-character products for its own nebentypus. -/
theorem cusp_mem_singleProduct_span (E : ∀ w : ℤ, Char → Set (Forms w))
    (eigen : ∀ w χ, E w χ ⊆ modFormCharSpace w χ) {k : ℤ} {χ : Char}
    (f : cuspFormCharSpace k χ)
    (global : (cuspToModFormCharSpace k χ f).val ∈
      Submodule.span ℂ (⋃ η, singleProductGenerators E k η)) :
    (cuspToModFormCharSpace k χ f).val ∈ Submodule.span ℂ (singleProductGenerators E k χ) := by
  rw [← inf_singleProduct_span E eigen k χ]
  exact ⟨global, (cuspToModFormCharSpace k χ f).property⟩

/-- Transfer an expansion in holomorphic single series and two-factor products
on `Γ₁(N)` to the complementary-character catalogue. The input families `T`
can mix character components. Their expansions into `E` are needed only at
the weights of the individual factors and singles. -/
theorem cusp_mem_singleProduct_span_of_factor_expansions
    (T : ∀ w : ℤ, Set (Forms w)) (E : ∀ w : ℤ, Char → Set (Forms w))
    (expand : ∀ w, T w ⊆ Submodule.span ℂ (⋃ η, E w η))
    (eigen : ∀ w χ, E w χ ⊆ modFormCharSpace w χ) {k : ℤ} {χ : Char}
    (f : cuspFormCharSpace k χ)
    (global : (cuspToModFormCharSpace k χ f).val ∈ Submodule.span ℂ
      (T k ∪ {F | ∃ (w v : ℤ) (weights : w + v = k), 0 < w ∧ 0 < v ∧
        ∃ a ∈ T w, ∃ b ∈ T v, (weights ▸ a.mul b) = F})) :
    (cuspToModFormCharSpace k χ f).val ∈ Submodule.span ℂ (singleProductGenerators E k χ) := by
  apply cusp_mem_singleProduct_span E eigen f
  refine Submodule.span_le.mpr (fun F hF => ?_) global
  rcases hF with h | ⟨w, v, rfl, hw, hv, a, ha, b, hb, rfl⟩
  · apply Submodule.span_mono _ (expand k h)
    exact Set.iUnion_mono fun η F hF => Or.inl hF
  · exact mul_mem_singleProduct_span E hw hv a b (expand w ha) (expand v hb)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
