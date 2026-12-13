module

public import Eisenstein.CuspBasis.Search.LevelOneCandidates
public import Eisenstein.CuspBasis.Search.Soundness
public import Eisenstein.CuspBasis.Search.ToricSpan
import all Eisenstein.CuspBasis.Search.ToricSpan
import all Eisenstein.CuspBasis.Search.ToricFactors
import all Eisenstein.CuspBasis.Search.ToricProjection
import Eisenstein.CuspBasis.Search.ToricWeightTwo

/-! The full-level spans in the analytic argument and the actual ordinary search. -/

public noncomputable section

open CongruenceSubgroup UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable (chars : (l : Label) → DirichletCharacter ℂ l.1)
local notation "Forms" => ModularForm (Gamma1 1)

/-- The span of the functions read from the full-level ordinary candidate arrays. -/
def levelOneOrdinarySpan (k : ℕ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ ((fun c : ProductColumn => c.toFunction k chars) ''
    {c | c ∈ ((levelOneCandidates k).map Subtype.val ++ (levelOneSingles k).map Subtype.val)})

private theorem primitive_factor_levelOne {w : ℤ} {η : (ZMod 1)ˣ →* ℂˣ}
    {F : Forms w} (h : F ∈ primitiveCharacterFactors w η) :
    (F : ℍ → ℂ) = 0 ∨ ∃ a : ℕ, (a : ℤ) = w ∧ 4 ≤ a ∧ Even a ∧
      (F : ℍ → ℂ) = factorFunction chars (principalFactor a) := by
  obtain ⟨⟨k, rfl, F, ⟨f, φ, t, _, hpar, level, form⟩, rfl⟩, _⟩ := h
  have prod := Nat.eq_one_of_dvd_one level
  have ht : t = 1 := Subtype.ext (Nat.eq_one_of_mul_eq_one_right prod)
  have hf : f = 1 := Subtype.ext (Nat.eq_one_of_mul_eq_one_left prod)
  subst f t
  obtain rfl : φ = 1 := φ.level_one' rfl
  have even : Even (k : ℕ) := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
    (by simpa only [MulChar.one_apply isUnit_one.neg] using hpar.symm)
  by_cases two : (k : ℕ) = 2
  · obtain rfl : k = 2 := Subtype.ext two
    exact Or.inl (form.trans weightTwoCorrection_one)
  · have ge : 4 ≤ (k : ℕ) := by
      have := Nat.even_iff.mp even
      have := k.pos
      omega
    refine Or.inr ⟨k, rfl, ge, even, form.trans ?_⟩
    have character : chars (1, 1) = 1 := (chars (1, 1)).level_one' rfl
    simp [principalFactor, factorFunction, k.ne_zero, character, PNat.coe_toPNat',
      show (1 : ℕ).toPNat' = 1 from rfl]
    rfl

private theorem coe_weight_transport {w v : ℤ} (h : w = v) (F : Forms w) :
    ((h ▸ F : Forms v) : ℍ → ℂ) = F := by subst v; rfl

private theorem product_mem_levelOne {a b k : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (ea : Even a) (eb : Even b) (sum : a + b = k) :
    factorFunction chars (principalFactor a) * factorFunction chars (principalFactor b) ∈
      levelOneOrdinarySpan chars k := by
  have ordered {x y : ℕ} (hx : 4 ≤ x) (hxy : x ≤ y) (ex : Even x) (ey : Even y)
      (h : x + y = k) :
      factorFunction chars (principalFactor x) * factorFunction chars (principalFactor y) ∈
        levelOneOrdinarySpan chars k := by
    let c : ProductColumn := ⟨1, principalFactor x, principalFactor y⟩
    have hc := (mem_levelOneCandidates_iff k c).mpr ⟨x, y, hx, hxy, ex, ey, h, rfl⟩
    apply Submodule.subset_span
    exact ⟨c, Array.mem_append.mpr (.inl hc), productColumn_one ..⟩
  rcases le_total a b with hab | hba
  · exact ordered ha hab ea eb sum
  · rw [mul_comm]
    exact ordered hb hba eb ea ((Nat.add_comm ..).trans sum)

/-- Any expansion in the full-level primitive singles and products in the toric
argument is an expansion in the functions of the executable ordinary arrays. -/
theorem mem_levelOneOrdinarySpan_of_primitive_span (k : ℕ) (χ : (ZMod 1)ˣ →* ℂˣ)
    (F : Forms (k : ℤ))
    (h : F ∈ Submodule.span ℂ (singleProductGenerators (primitiveCharacterFactors (N := 1)) k χ)) :
    (F : ℍ → ℂ) ∈ levelOneOrdinarySpan chars k := by
  induction h using Submodule.span_induction with
  | mem F hF =>
    rcases hF with h | ⟨w, v, weights, α, β, _, _, _, f, hf, g, hg, rfl⟩
    · rcases primitive_factor_levelOne chars h with h0 | ⟨a, eq, ge, even, form⟩
      · exact h0 ▸ Submodule.zero_mem _
      · have ha : a = k := by exact_mod_cast eq
        subst a
        rw [form]
        let c : ProductColumn := ⟨1, principalFactor k, Factor.unit⟩
        have hc := (mem_levelOneSingles_iff k c).mpr ⟨ge, even, rfl⟩
        apply Submodule.subset_span
        exact ⟨c, Array.mem_append.mpr (.inr hc), ProductColumn.toFunction_single ..⟩
    · rw [coe_weight_transport, ModularForm.coe_mul]
      rcases primitive_factor_levelOne chars hf with h0 | ⟨a, ha, ga, ea, fa⟩
      · simp [h0]
      rcases primitive_factor_levelOne chars hg with h0 | ⟨b, hb, gb, eb, fb⟩
      · simp [h0]
      rw [fa, fb]
      exact product_mem_levelOne chars ga gb ea eb (by omega)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ r hx

/-- At full level the toric expansion hypothesis places the cusp form in the
ordinary columns of the actual search, with no assumption on its execution. -/
theorem mem_levelOneOrdinarySpan_of_toricExpansion (k : ℕ) {χ : (ZMod 1)ˣ →* ℂˣ}
    (f : cuspFormCharSpace (k : ℤ) χ) (h : ToricExpansion (cuspToModFormCharSpace k χ f).val) :
    ((cuspToModFormCharSpace k χ f).val : ℍ → ℂ) ∈ levelOneOrdinarySpan chars k :=
  mem_levelOneOrdinarySpan_of_primitive_span chars k χ _
    (cusp_mem_ordinary_span_of_toricExpansion f h)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
