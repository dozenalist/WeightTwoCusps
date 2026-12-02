module

public import Dimension.Character.FrickePlacesOrdinary
public import Dimension.Character.FrickeSimpleZeros

/-! # How the cusp and elliptic fibres contribute to the character divisor -/

@[expose] public noncomputable section

open AlgebraicCurve
namespace WeightTwoCusps.CharacterDimension

variable {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]

theorem finiteOrderLocus (f : F) (p : ℤ → Prop) (h : ¬ p 0) :
    Finite {v : Place ℂ F // p (v.ord f)} := by
  classical
  by_cases hf : f = 0
  · subst f
    let : IsEmpty {v : Place ℂ F // p (v.ord 0)} :=
      ⟨fun v ↦ h (by simpa only [Place.ord_zero] using v.property)⟩
    infer_instance
  · let D := ordDivisor (K := ℂ) f hf
    let e (v : {v : Place ℂ F // p (v.ord f)}) : D.support :=
      ⟨v.val, Finsupp.mem_support_iff.mpr (by
        change ordDivisor f hf v.val ≠ 0
        rw [ordDivisor_apply]
        exact fun hv ↦ h (hv ▸ v.property))⟩
    exact Finite.of_injective e (fun a b he ↦ Subtype.ext (congrArg (fun x : D.support ↦ x.val) he))

instance fintypeOrdPos (f : F) : Fintype {v : Place ℂ F // 0 < v.ord f} :=
  letI := finiteOrderLocus f (0 < ·) (lt_irrefl _)
  Fintype.ofFinite _

instance fintypeOrdNeg (f : F) : Fintype {v : Place ℂ F // v.ord f < 0} :=
  letI := finiteOrderLocus f (· < 0) (lt_irrefl _)
  Fintype.ofFinite _

omit [IsCurveOver ℂ F] in
private theorem sum_single_on_locus (D : Divisor ℂ F) (p : Place ℂ F → Prop)
    [Fintype {v // p v}] [DecidablePred p] (v : Place ℂ F) :
    (∑ x : {v // p v}, Finsupp.single x.val (D x.val)) v = if p v then D v else 0 := by
  classical
  rw [Finsupp.finsetSum_apply]
  by_cases hv : p v
  · rw [ite_eq_left hv, Finset.sum_eq_single (⟨v,hv⟩ : Subtype p)]
    · simp
    · exact fun x _ hx ↦ Finsupp.single_eq_of_ne (fun e ↦ hx (Subtype.ext e.symm))
    · simp
  · rw [ite_eq_right hv]
    exact Finset.sum_eq_zero (fun x _ ↦ Finsupp.single_eq_of_ne (fun e ↦ hv (e.symm ▸ x.property)))

/-- A divisor concentrated above infinity, zero and 1728 has degree equal to
the sum of its coefficients in those three fibres. -/
theorem degree_eq_three_fibers {j : F} (hj : j ≠ 0) (hsub : j - 1728 ≠ 0)
    (D : Divisor ℂ F) (hD : ∀ v : Place ℂ F, v.ord j = 0 → v.ord (j - 1728) = 0 → D v = 0) :
    D.degree = (∑ v : {v : Place ℂ F // v.ord j < 0}, D v.val) +
      (∑ v : {v : Place ℂ F // 0 < v.ord j}, D v.val) +
      (∑ v : {v : Place ℂ F // 0 < v.ord (j - 1728)}, D v.val) := by
  classical
  have hdiv : D = (∑ v : {v : Place ℂ F // v.ord j < 0}, Finsupp.single v.val (D v.val)) +
      (∑ v : {v : Place ℂ F // 0 < v.ord j}, Finsupp.single v.val (D v.val)) +
      (∑ v : {v : Place ℂ F // 0 < v.ord (j - 1728)}, Finsupp.single v.val (D v.val)) := by
    ext v
    simp only [Finsupp.add_apply, sum_single_on_locus]
    have hs := ord_shift_by_constant hj v (c := 1728) (by norm_num) (by simpa only [map_ofNat] using hsub)
    simp only [map_ofNat] at hs
    split_ifs <;> first | omega | exact hD v (by omega) (by omega)
  have he := congrArg Divisor.degree hdiv
  simpa only [map_add, map_sum, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one] using he

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E
local notation "n" => Fintype.card (ZMod N)ˣ

/-- Only the cusp and elliptic fibres contribute to the degree of the character remainder. -/
theorem degree_characterRemainder_eq_three_fibers {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    let R := divisorRemainder (frickeCuspPoleBound E k +
      ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
    R.degree = (∑ v : {v : Place ℂ L // v.ord J < 0}, R v.val) +
      (∑ v : {v : Place ℂ L // 0 < v.ord J}, R v.val) +
      (∑ v : {v : Place ℂ L // 0 < v.ord (J - 1728)}, R v.val) :=
  degree_eq_three_fibers (gamma0FrickeJ_transcendental N E).ne_zero
    (by simpa only [map_ofNat] using gamma0FrickeJ_sub_ne_zero N E 1728) _ (characterRemainder_at_ordinary N E A hA)

end WeightTwoCusps.CharacterDimension
