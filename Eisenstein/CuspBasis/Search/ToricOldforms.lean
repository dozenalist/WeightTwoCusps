module

public import Eisenstein.CuspBasis.Search.ToricSpan
public import TauCeti.NumberTheory.ModularForms.Newforms.Decomposition
import all Eisenstein.CuspBasis.Search.ToricSpan
import all Eisenstein.CuspBasis.Search.ToricProjection
import all TauCeti.NumberTheory.ModularForms.Degeneracy

/-! Reduction of ordinary spanning to toric expansions of newforms at their native levels. -/

public noncomputable section
open CongruenceSubgroup UpperHalfPlane TauCeti HeckeRing.GL2
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private def dilatePositive (d : ℕ+) : (ℕ+ → ℂ) →ₗ[ℂ] (ℕ+ → ℂ) where
  toFun v n := if h : (d : ℕ) ∣ (n : ℕ) then
    v ⟨n / d, Nat.div_pos (Nat.le_of_dvd n.pos h) d.pos⟩ else 0
  map_add' f g := by
    funext n
    by_cases h : (d : ℕ) ∣ (n : ℕ)
    · simp [h]
      rfl
    · simp [h]
  map_smul' c f := by
    funext n
    by_cases h : (d : ℕ) ∣ (n : ℕ)
    · simp [h]
      rfl
    · simp [h]

private theorem dilatePositive_raw {N M : ℕ} (d k : ℕ+) (level : (d : ℕ) * M ∣ N) :
    (Submodule.span ℂ (primitiveFactorPrefixes M k)).map (dilatePositive d) ≤
      Submodule.span ℂ (primitiveFactorPrefixes N k) := by
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨f, φ, t, prim, par, hlevel, rfl⟩, rfl⟩
  apply Submodule.subset_span
  refine ⟨f, φ, d * t, prim, par, ?_, ?_⟩
  · simpa [Nat.mul_assoc] using (Nat.mul_dvd_mul_left (d : ℕ) hlevel).trans level
  · funext n
    by_cases h : (d : ℕ) ∣ (n : ℕ)
    · obtain ⟨j, hj⟩ := h
      have hjpos : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ n.pos)
      simp [dilatePositive, fourierCoeff, hj, hjpos.ne', d.ne_zero,
        Nat.mul_dvd_mul_iff_left d.pos, Nat.mul_div_mul_left _ _ d.pos]
    · have hdt : ¬ ((d * t : ℕ+) : ℕ) ∣ (n : ℕ) := fun e => h ((dvd_mul_right ..).trans e)
      simp [dilatePositive, h, fourierCoeff_of_not_dvd _ _ _ hdt]

private theorem raise_toric_factor {M N : ℕ} [NeZero M] [NeZero N]
    (d k : ℕ+) (h : (d : ℕ) * M ∣ N) (F : ModularForm (Gamma1 M) (k : ℕ))
    (hF : F ∈ toricForms M k) :
    TauCeti.ModularForm.levelRaise (d : ℕ) (Gamma1_map_le_conjAct_scaleGL_of_dvd h) F ∈
      Submodule.span ℂ (primitiveFactors N k) := by
  obtain ⟨g, L, rfl, u, coeff⟩ := hF
  apply mem_primitiveFactor_span_of_coeffs
  apply dilatePositive_raw d k h
  refine ⟨_, toricCoefficients_mem_primitive_span k g u, ?_⟩
  funext n
  rw [TauCeti.ModularForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map _)
    (one_mem_strictPeriods_Gamma1_map _)]
  by_cases dv : (d : ℕ) ∣ (n : ℕ)
  · simpa [dilatePositive, dv] using
      (coeff ⟨n / d, Nat.div_pos (Nat.le_of_dvd n.pos dv) d.pos⟩).symm
  · simp [dilatePositive, dv]

/-- At a multiple of the scaled level, the ordinary catalogue contains any level-raise
of a toric expansion. The corrected weight-two factors are handled by modularity. -/
theorem levelRaise_mem_ordinary_span {M N : ℕ} [NeZero M] [NeZero N]
    {k : ℤ} (d : ℕ+) (h : (d : ℕ) * M ∣ N) (F : ModularForm (Gamma1 M) k)
    (toric : ToricExpansion F) :
    TauCeti.ModularForm.levelRaise (d : ℕ) (Gamma1_map_le_conjAct_scaleGL_of_dvd h) F ∈
      Submodule.span ℂ (⋃ η, singleProductGenerators (primitiveCharacterFactors (N := N)) k η) := by
  let V (w : ℤ) := TauCeti.ModularForm.levelRaiseₗ (k := w) (d : ℕ)
    (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
  let E := primitiveCharacterFactors (N := N)
  let S := Submodule.span ℂ (⋃ η, singleProductGenerators E k η)
  have factor (w : ℤ) (G : ModularForm (Gamma1 M) w)
      (hg : G ∈ atIntWeight (toricForms M) w) :
      V w G ∈ Submodule.span ℂ (⋃ η, E w η) := by
    obtain ⟨v, rfl, G, hg, rfl⟩ := hg
    refine Submodule.span_mono ?_ (raise_toric_factor d v h G hg)
    intro A ha
    obtain ⟨η, hη⟩ := primitiveFactor_mem_eigenspace ha
    exact Set.mem_iUnion.mpr ⟨η, ⟨v, rfl, A, ha, rfl⟩, hη⟩
  change F ∈ S.comap (V k)
  refine Submodule.span_le.mpr (fun A hA => ?_) toric
  rcases hA with hA | ⟨w, v, rfl, hw, hv, A, ha, B, hb, rfl⟩
  · change V k A ∈ Submodule.span ℂ (⋃ η, singleProductGenerators E k η)
    refine Submodule.span_mono ?_ (factor k A hA)
    exact Set.iUnion_mono fun η G hG => Or.inl hG
  · change V (w + v) (A.mul B) ∈ Submodule.span ℂ (⋃ η, singleProductGenerators E (w + v) η)
    have eq : V (w + v) (A.mul B) = (V w A).mul (V v B) := by
      ext z
      simp [V, ModularForm.coe_mul]
    rw [eq]
    exact mul_mem_singleProduct_span E hw hv _ _ (factor w A ha) (factor v B hb)

/-- It suffices to prove Borisov–Gunnells for normalized newforms at their native levels
dividing the requested level. This covers oldforms and arbitrary target eigenspaces. -/
theorem cusp_mem_ordinary_span_of_newform_toric {N : ℕ} [NeZero N] {k : ℤ}
    (newforms : ∀ (M : ℕ) [NeZero M], M ∣ N → ∀ g : Newform M k,
      ToricExpansion (CuspForm.toModularFormₗ g.toCuspForm))
    {χ : (ZMod N)ˣ →* ℂˣ} (f : cuspFormCharSpace k χ) :
    (cuspToModFormCharSpace k χ f).val ∈
      Submodule.span ℂ (singleProductGenerators (primitiveCharacterFactors (N := N)) k χ) := by
  apply cusp_mem_singleProduct_span _ (fun _ _ _ h => h.2) f
  let S := Submodule.span ℂ (⋃ η, singleProductGenerators (primitiveCharacterFactors (N := N)) k η)
  have all : ⊤ ≤ S.comap CuspForm.toModularFormₗ := by
    rw [← Newform.span_levelRaise_eq_top N k, Submodule.span_le]
    rintro _ ⟨M, d, hM, hd, h, g, rfl⟩
    let d' : ℕ+ := ⟨d, NeZero.pos d⟩
    have hg := levelRaise_mem_ordinary_span d' h _ (newforms M (dvd_of_mul_left_dvd h) g)
    have eq : CuspForm.toModularFormₗ (TauCeti.CuspForm.levelRaise d
        (Gamma1_map_le_conjAct_scaleGL_of_dvd h) g.toCuspForm) =
        TauCeti.ModularForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd h)
          (CuspForm.toModularFormₗ g.toCuspForm) := by ext z; simp
    change CuspForm.toModularFormₗ _ ∈ S
    rw [eq]
    exact hg
  rw [coe_cuspToModFormCharSpace, ← CuspForm.toModularFormₗ_eq_coe]
  exact all (Submodule.mem_top : f.val ∈ ⊤)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
