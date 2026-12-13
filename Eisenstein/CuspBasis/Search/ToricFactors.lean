module

public import Eisenstein.CuspBasis.Search.ToricCoefficients
import all Eisenstein.CuspBasis.Search.ToricCoefficients
public import Eisenstein.TorsionWeightOneRealization
import Eisenstein.CuspBasis.Search.ToricWeightTwo
import Eisenstein.Tactic.ProductCoefficient
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Positive

/-! # Lifting positive toric Fourier coefficients to the ordinary factor span -/

public noncomputable section

open UpperHalfPlane CongruenceSubgroup
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Primitive factors whose weighted-divisor character is `φ` and whose other character
has conductor one, considered as modular forms on the common group. -/
def primitiveFactors (N : ℕ) (k : ℕ+) : Set (ModularForm (Gamma1 N) (k : ℕ)) :=
  {F | ∃ (f : ℕ+) (φ : DirichletCharacter ℂ (f : ℕ)) (t : ℕ+),
    φ.IsPrimitive ∧ φ (-1) = (-1 : ℂ) ^ (k : ℕ) ∧ (t : ℕ) * (f : ℕ) ∣ N ∧
    (F : ℍ → ℂ) = productFactor k φ (1 : DirichletCharacter ℂ 1) t}

/-- The one-character factors in the ordering and with the exclusions used when
enumerating ordinary factors. In weight one the conductor-one character is on the left. -/
def orderedPrimitiveFactors (N : ℕ) (k : ℕ+) : Set (ModularForm (Gamma1 N) (k : ℕ)) :=
  {F | ∃ (f : ℕ+) (φ : DirichletCharacter ℂ (f : ℕ)) (t : ℕ+),
    φ.IsPrimitive ∧ φ (-1) = (-1 : ℂ) ^ (k : ℕ) ∧ (t : ℕ) * (f : ℕ) ∣ N ∧
    ¬(k = 2 ∧ f = 1 ∧ t = 1) ∧
    (F : ℍ → ℂ) = if k = 1 then productFactor 1 (1 : DirichletCharacter ℂ 1) φ t
      else productFactor k φ (1 : DirichletCharacter ℂ 1) t}

/-- The two catalogue conventions preserve the span as functions, including normalization. -/
theorem span_primitiveFactors_eq_ordered (N : ℕ) (k : ℕ+) :
    Submodule.span ℂ (primitiveFactors N k) = Submodule.span ℂ (orderedPrimitiveFactors N k) := by
  have swap (f : ℕ+) (φ : DirichletCharacter ℂ (f : ℕ)) (t : ℕ+) :
      (if k = 1 then productFactor 1 (1 : DirichletCharacter ℂ 1) φ t
        else productFactor k φ (1 : DirichletCharacter ℂ 1) t) =
        productFactor k φ (1 : DirichletCharacter ℂ 1) t := by
    split_ifs with hw
    · subst k
      exact productFactor_one_swap _ _ _
    · rfl
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro F ⟨f, φ, t, prim, hpar, level, form⟩
    by_cases excluded : k = 2 ∧ f = 1 ∧ t = 1
    · obtain ⟨rfl, rfl, rfl⟩ := excluded
      obtain rfl : φ = 1 := φ.level_one' rfl
      have hz : F = 0 := DFunLike.coe_injective (form.trans weightTwoCorrection_one)
      exact hz ▸ Submodule.zero_mem _
    · apply Submodule.subset_span
      exact ⟨f, φ, t, prim, hpar, level, excluded, form.trans (swap f φ t).symm⟩
  · apply Submodule.span_mono
    rintro F ⟨f, φ, t, prim, hpar, level, _, form⟩
    exact ⟨f, φ, t, prim, hpar, level, form.trans (swap f φ t)⟩

private def positiveCoeffs {N : ℕ} [NeZero N] (k : ℕ+) :
    ModularForm (Gamma1 N) (k : ℕ) →ₗ[ℂ] (ℕ+ → ℂ) :=
  LinearMap.pi fun n => (PowerSeries.coeff (n : ℕ)).comp
    (TauCeti.ModularForm.qExpansionLinearMap one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) _)

private theorem positiveCoeffs_apply {N : ℕ} [NeZero N] (k : ℕ+)
    (G : ModularForm (Gamma1 N) (k : ℕ)) (n : ℕ+) :
    positiveCoeffs k G n = (qExpansion 1 G).coeff n := by
  simp only [positiveCoeffs, LinearMap.pi_apply, LinearMap.comp_apply,
    TauCeti.ModularForm.qExpansionLinearMap_apply]

private theorem positiveCoeffs_injective {N : ℕ} [NeZero N] (k : ℕ+) :
    Function.Injective (positiveCoeffs (N := N) k) := by
  intro G H e
  apply TauCeti.ModularForm.eq_of_forall_pos_qExpansion_coeff_eq one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) (by exact_mod_cast k.ne_zero)
  intro n hn
  exact (positiveCoeffs_apply k G ⟨n, hn⟩).symm.trans
    ((congrFun e ⟨n, hn⟩).trans (positiveCoeffs_apply k H ⟨n, hn⟩))

/-- Positive Fourier coefficients determine membership in the span of the actual normalized
primitive factors. This includes weight one. The raw principal row in weight two instead
uses the corrected factors. -/
theorem mem_primitiveFactor_span_iff {N : ℕ} [NeZero N] (k : ℕ+) (hk : (k : ℕ) ≠ 2)
    (F : ModularForm (Gamma1 N) (k : ℕ)) :
    F ∈ Submodule.span ℂ (primitiveFactors N k) ↔
      (fun n : ℕ+ => (qExpansion 1 F).coeff n) ∈
        Submodule.span ℂ (primitiveFactorPrefixes N k) := by
  let Q := positiveCoeffs (N := N) k
  have eval (G : ModularForm (Gamma1 N) (k : ℕ)) (n : ℕ+) : Q G n = (qExpansion 1 G).coeff n :=
    positiveCoeffs_apply k G n
  have image : Q '' (primitiveFactors N k) = primitiveFactorPrefixes N k := by
    ext v
    constructor
    · rintro ⟨G, ⟨f, φ, t, primitive, hpar, level, form⟩, rfl⟩
      refine ⟨f, φ, t, primitive, hpar, level, ?_⟩
      funext n
      rw [eval, form]
      apply qExpansion_productFactor_coeff _ _ _ _ (fun h => hk h.1)
      simpa only [MulChar.one_apply isUnit_one.neg, one_mul] using hpar
    · rintro ⟨f, φ, t, primitive, hpar, level, rfl⟩
      have par : (1 : DirichletCharacter ℂ 1) (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ) := by
        simpa only [MulChar.one_apply isUnit_one.neg, one_mul] using hpar
      let R := productFactorRealization (N := N) (1 : DirichletCharacter ℂ 1) φ k t
        (by simpa only [one_mul] using level) par
          DirichletCharacter.isPrimitive_one_level_one primitive
      refine ⟨R.val.val, ⟨f, φ, t, primitive, hpar, level, R.property⟩, ?_⟩
      funext n
      rw [eval, R.property]
      exact qExpansion_productFactor_coeff _ _ _ _ (fun h => hk h.1) par n
  rw [show (fun n : ℕ+ => (qExpansion 1 F).coeff n) = Q F from funext fun n => (eval F n).symm]
  rw [← image, ← Submodule.map_span]
  constructor
  · exact fun h => ⟨F, h, rfl⟩
  · rintro ⟨G, hG, e⟩
    exact positiveCoeffs_injective k e ▸ hG

/-- The raw principal series contributes at most a multiple of the full-level `E₂` row
in addition to the modular factor rows. Modularity forces that multiple to vanish. -/
theorem mem_primitiveFactor_span_of_coeffs {N : ℕ} [NeZero N] (k : ℕ+)
    (F : ModularForm (Gamma1 N) (k : ℕ))
    (coeffs : (fun n : ℕ+ => (qExpansion 1 F).coeff n) ∈
      Submodule.span ℂ (primitiveFactorPrefixes N k)) :
    F ∈ Submodule.span ℂ (primitiveFactors N k) := by
  by_cases h2 : (k : ℕ) = 2
  · obtain rfl : k = 2 := Subtype.ext h2
    let Q := positiveCoeffs (N := N) 2
    let P := Submodule.span ℂ (primitiveFactors N 2)
    let E (n : ℕ+) := fourierCoeff 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1 n
    let S := P.map Q ⊔ ℂ ∙ E
    have left : P.map Q ≤ S := le_sup_left
    have right : ℂ ∙ E ≤ S := le_sup_right
    have gen : Submodule.span ℂ (primitiveFactorPrefixes N 2) ≤ S := by
      apply Submodule.span_le.mpr
      rintro v ⟨f, φ, t, primitive, hpar, level, hv⟩
      have par : (1 : DirichletCharacter ℂ 1) (-1) * φ (-1) = (-1 : ℂ) ^ ((2 : ℕ+) : ℕ) := by
        simpa only [MulChar.one_apply isUnit_one.neg, one_mul] using hpar
      let R := productFactorRealization (N := N) (1 : DirichletCharacter ℂ 1) φ 2 t
        (by simpa only [one_mul] using level) par
          DirichletCharacter.isPrimitive_one_level_one primitive
      have hR : Q R.val.val ∈ P.map Q :=
        ⟨_, Submodule.subset_span ⟨f, φ, t, primitive, hpar, level, R.property⟩, rfl⟩
      by_cases principal : (f : ℕ) = 1
      · obtain rfl : f = 1 := Subtype.ext principal
        obtain rfl : φ = 1 := φ.level_one' rfl
        have differential : Q R.val.val = E - ((t : ℕ) : ℂ) • v := by
          funext n
          rw [positiveCoeffs_apply, R.property, hv]
          change (qExpansion 1 (productFactor 2 (1 : DirichletCharacter ℂ 1)
            (1 : DirichletCharacter ℂ 1) t)).coeff n =
              fourierCoeff 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1 n -
                (t : ℕ) * fourierCoeff 2
                  (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t n
          rw [coeff_corrected_factor]
          by_cases ht : (t : ℕ) ∣ (n : ℕ) <;>
            simp [fourierCoeff, n.ne_zero, ht, DirichletCharacter.twistedDivisorSum_modOne_eq_sigma]
              <;> ring
        have hE : E ∈ ℂ ∙ E := Submodule.mem_span_singleton_self E
        have hP : ((t : ℕ) : ℂ) • v ∈ S := by
          rw [← sub_sub_cancel E (((t : ℕ) : ℂ) • v), ← differential]
          exact S.sub_mem (right hE) (left hR)
        have ht : ((t : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr t.ne_zero
        simpa [smul_smul, ht] using S.smul_mem ((t : ℕ) : ℂ)⁻¹ hP
      · have he : Q R.val.val = v := by
          funext n
          rw [positiveCoeffs_apply, R.property, hv]
          exact qExpansion_productFactor_coeff _ _ _ _ (fun h => principal h.2.1) par n
        exact left (he ▸ hR)
    have hQ : Q F ∈ S := by
      rw [show Q F = fun n : ℕ+ => (qExpansion 1 F).coeff n from funext (positiveCoeffs_apply 2 F)]
      exact gen coeffs
    obtain ⟨_, ⟨G, hG, rfl⟩, v, hv, e⟩ := Submodule.mem_sup.mp hQ
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have diff : Q (F - G) = a • E := by rw [map_sub, ← e]; abel
    have hz := eq_zero_of_positive_coeff_rawWeightTwo (F - G) a (fun n =>
      (positiveCoeffs_apply 2 (F - G) n).symm.trans (congrFun diff n))
    have eq : G = F := positiveCoeffs_injective 2 (by simpa [hz] using e)
    exact eq ▸ hG
  · exact (mem_primitiveFactor_span_iff k h2 F).mpr coeffs

/-- A modular form with the positive Fourier coefficients of a toric residue class pair
is a linear combination of the primitive, dilated factors in the search normalization. -/
theorem toricForm_mem_primitiveFactor_span (k g : ℕ+)
    {L : ℕ} [NeZero L] (u : (ZMod L)ˣ) (F : ModularForm (Gamma1 (g * L)) (k : ℕ))
    (coeff : ∀ n : ℕ+, (qExpansion 1 F).coeff n =
      progressionCoeff k (g * L) (g * (u : ZMod L).val) n +
        (-1 : ℂ) ^ (k : ℕ) *
          progressionCoeff k (g * L) (g * ((-u : (ZMod L)ˣ) : ZMod L).val) n) :
    F ∈ Submodule.span ℂ (primitiveFactors (g * L) k) := by
  apply mem_primitiveFactor_span_of_coeffs
  rw [funext coeff]
  exact toricCoefficients_mem_primitive_span k g u

end WeightTwoCusps.Eisenstein.CuspBasis.Search
