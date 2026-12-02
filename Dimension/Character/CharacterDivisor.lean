module

public import Dimension.Character.FrickeEmbedding
public import Dimension.Character.DivisorFloor
public import Dimension.Character.CharacterSturm
import Mathlib.Tactic

/-! # A divisor for the quotient of two character forms

With n = φ(N), the function associated to f is f^(12n)/Δ^(kn).
Its quotient by the same function for a reference A is (f/A)^(12n).
Taking the integral part of the resulting pole bound gives the divisor
for the original cusp forms on the Γ₀ fixed field.
-/

@[expose] public noncomputable section
open scoped MatrixGroups UpperHalfPlane Manifold ModularForm
open AlgebraicCurve CongruenceSubgroup UpperHalfPlane
open P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open scoped HolDiff

namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N] {E : Type*} [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

local notation "R" => ModularCurve.LevelN.ring N
local notation "n" => Fintype.card (ZMod N)ˣ

theorem RepresentsFricke.mul {g h : ℍ → ℂ} {x y : E}
    (hx : RepresentsFricke N E g x) (hy : RepresentsFricke N E h y) :
    RepresentsFricke N E (g * h) (x * y) := by
  obtain ⟨a, b, hb, hg, rfl⟩ := hx
  obtain ⟨c, d, hd, hh, rfl⟩ := hy
  refine ⟨a*c, b*d, mul_ne_zero hb hd, ?_, ?_⟩
  · change (g*h)*(b.val*d.val) = a.val*c.val
    rw [← hg, ← hh]
    ring
  · simp [div_mul_div_comm]

theorem RepresentsFricke.pow {g : ℍ → ℂ} {x : E}
    (hx : RepresentsFricke N E g x) (m : ℕ) : RepresentsFricke N E (g^m) (x^m) := by
  obtain ⟨a, b, hb, hg, rfl⟩ := hx
  refine ⟨a^m, b^m, pow_ne_zero _ hb, ?_, ?_⟩
  · change g^m * b.val^m = a.val^m
    rw [← mul_pow, hg]
  · simp [div_pow]

/-- Agreement away from the zeros of a single nonzero holomorphic function
suffices to identify two represented elements of the Fricke field. -/
theorem RepresentsFricke.eq_of_agree {g h u : ℍ → ℂ} {x y : E}
    (hx : RepresentsFricke N E g x) (hy : RepresentsFricke N E h y)
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) (hu₀ : u ≠ 0)
    (hagree : ∀ τ, u τ ≠ 0 → g τ = h τ) : x = y := by
  obtain ⟨a, b, hb, hg, rfl⟩ := hx
  obtain ⟨c, d, hd, hh, rfl⟩ := hy
  have hz : ((a*d-c*b : R).val * u) = 0 := by
    funext τ
    change (a.val τ * d.val τ - c.val τ * b.val τ) * u τ = 0
    by_cases hτ : u τ = 0
    · simp [hτ]
    · rw [← hg, ← hh]
      simp only [Pi.mul_apply, hagree τ hτ]
      ring
  have h := ((UpperHalfPlane.mul_eq_zero_iff
    (HolDiff.mdifferentiable_of_mem N (a*d-c*b : R).property) hu).mp hz).resolve_right hu₀
  have he : a * d = c * b := sub_eq_zero.mp (Subtype.ext h : a*d-c*b = 0)
  rw [div_eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hb)
    ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd), ← map_mul, ← map_mul, he]

variable {χ : DirichletCharacter ℂ N} {k : ℕ}

def clearedCharacterPower (f : modFormCharSpace (k : ℤ) χ.toUnitHom) : ℍ → ℂ :=
  ⇑f.val ^ (12*n) / ModularForm.discriminant ^ (k*n)

/-- The discriminant-cleared power is a rational function already on X₀(N). -/
theorem exists_clearedCharacterPower (f : modFormCharSpace (k : ℤ) χ.toUnitHom) :
    ∃ x : gamma0FrickeField N E, RepresentsFricke N E (clearedCharacterPower f) x.val := by
  let P := ModularForm.mcast (by push_cast; ring :
    12 * ((n : ℤ) * k) = ((k*n : ℕ) : ℤ) * 12) ((powerToGamma0 f).pow 12)
  let Q := (CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow (k*n)
  have hP : ⇑P = ⇑f.val ^ (12*n) := by
    rw [show ⇑P = ⇑((powerToGamma0 f).pow 12) from ModularForm.coe_mcast ..,
      ModularForm.coe_pow, coe_powerToGamma0, ← pow_mul, Nat.mul_comm]
  have hQ : ⇑Q = ModularForm.discriminant ^ (k*n) := ModularForm.coe_pow _ _
  obtain ⟨a,b,hb,h⟩ := exists_frickeFraction_div_discriminant (k*n)
    (ModularForm.restrict (Gamma1_map_le_Gamma0_map N) P)
  have hab : clearedCharacterPower f * b.val = a.val := by
    change (⇑P / ModularForm.discriminant ^ (k*n)) * b.val = a.val at h
    simpa only [hP, clearedCharacterPower] using h
  refine ⟨⟨_, (IntermediateField.mem_fixedField_iff _ _).mpr ?_⟩, a, b, hb, hab, rfl⟩
  rintro _ ⟨γ,rfl⟩
  apply frickeFraction_fixed_of_invariant E hb hab
  intro τ
  let g : SL(2, ℤ) := (γ : SL(2, ℤ))⁻¹
  have hs := ModularForm.div_slash_SL2 (((k*n : ℕ) : ℤ)*12) (((k*n : ℕ) : ℤ)*12) g ⇑P ⇑Q
  have hsP : ⇑P ∣[((k*n : ℕ) : ℤ)*12] g = ⇑P :=
    P.slash_action_eq' _ ⟨g, (Gamma0 N).inv_mem γ.property, rfl⟩
  have hsQ : ⇑Q ∣[((k*n : ℕ) : ℤ)*12] g = ⇑Q := Q.slash_action_eq' _ ⟨g, rfl⟩
  rw [sub_self, hsP, hsQ] at hs
  have ht := congrFun hs τ
  change clearedCharacterPower f (g • τ) = clearedCharacterPower f τ
  simpa only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, hP, hQ,
    clearedCharacterPower, g] using ht

variable (E)
def frickeCharacterPower (f : modFormCharSpace (k : ℤ) χ.toUnitHom) : gamma0FrickeField N E :=
  (exists_clearedCharacterPower (E := E) f).choose

theorem represents_frickeCharacterPower (f : modFormCharSpace (k : ℤ) χ.toUnitHom) :
    RepresentsFricke N E (clearedCharacterPower f) (frickeCharacterPower E f).val :=
  (exists_clearedCharacterPower (E := E) f).choose_spec

theorem frickeRatioMap_pow_mul (A f : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    frickeRatioMap E A hA f ^ (12*n) * frickeCharacterPower E A = frickeCharacterPower E f := by
  apply Subtype.ext
  apply (((represents_frickeRatioMap E A hA f).pow (12*n)).mul
    (represents_frickeCharacterPower E A)).eq_of_agree (represents_frickeCharacterPower E f) A.val.holo'
    (fun h ↦ hA (Subtype.ext (DFunLike.coe_injective h)))
  intro τ hτ
  change (f.val τ / A.val τ) ^ (12*n) *
    (A.val τ ^ (12*n) / ModularForm.discriminant τ ^ (k*n)) =
    f.val τ ^ (12*n) / ModularForm.discriminant τ ^ (k*n)
  rw [div_pow]
  have hτ' : A.val τ ≠ 0 := hτ
  field_simp [hτ', ModularForm.discriminant_ne_zero]

theorem frickeCharacterPower_ne_zero (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    frickeCharacterPower E A ≠ 0 := by
  intro h
  obtain ⟨a, b, hb, hab, hx⟩ := represents_frickeCharacterPower E A
  rw [h] at hx
  have ha : a = 0 := (IsFractionRing.injective R E) <| Eq.trans
    ((div_eq_zero_iff.mp hx.symm).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hb)) (map_zero _).symm
  rw [ha] at hab
  have hz : (⇑A.val : ℍ → ℂ) ^ (12*n) * b.val = 0 := by
    funext τ
    have hh := congrFun hab τ
    change A.val τ ^ (12*n) / ModularForm.discriminant τ ^ (k*n) * b.val τ = 0 at hh
    rwa [div_mul_eq_mul_div, div_eq_zero_iff, or_iff_left
      (pow_ne_zero _ (ModularForm.discriminant_ne_zero τ))] at hh
  have hz' := ((UpperHalfPlane.mul_eq_zero_iff (A.val.holo'.pow _) (HolDiff.mdifferentiable_of_mem
    N b.property)).mp hz).resolve_right (fun hh ↦ hb (Subtype.ext hh))
  apply hA
  apply Subtype.ext
  apply ModularForm.ext
  intro τ
  exact eq_zero_of_pow_eq_zero (congrFun hz' τ)

local notation "F₀" => (gamma0FrickeField N E)

/-- A pole bound for cleared cusp forms gives a linear injection into the
explicit coefficientwise floor on X₀(N). -/
theorem exists_cuspSections_divisorFloor (A : modFormCharSpace (k : ℤ) χ.toUnitHom)
    (hA : A ≠ 0) (C P : Divisor ℂ F₀)
    (hP : ∀ v, P v = v.ord (frickeCharacterPower E A))
    (hC : ∀ f : cuspFormsWithCharacter k χ,
      frickeCharacterPower E (cuspToModFormCharSpace k χ.toUnitHom f) ∈ LSpace C) :
    ∃ Φ : cuspFormsWithCharacter k χ →ₗ[ℂ] LSpace (divisorFloor (C+P) (12*n)),
      Function.Injective Φ ∧ ∀ f, (Φ f).val =
        frickeRatioMap E A hA (cuspToModFormCharSpace k χ.toUnitHom f) := by
  let L := (frickeRatioMap E A hA).comp (cuspToModFormCharSpace k χ.toUnitHom)
  have hL (f : cuspFormsWithCharacter k χ) : L f ∈ LSpace (divisorFloor (C+P) (12*n)) := by
    apply (mem_divisorFloor_iff (Nat.mul_pos (by decide : 0 < 12) Fintype.card_pos)
      C P (frickeCharacterPower_ne_zero E A hA) hP _).mpr
    change frickeRatioMap E A hA _ ^ (12*n) * frickeCharacterPower E A ∈ LSpace C
    rw [frickeRatioMap_pow_mul]
    exact hC f
  refine ⟨L.codRestrict _ hL, ?_, fun _ ↦ rfl⟩
  intro f g h
  exact (frickeRatioMap_injective E A hA).comp (cuspToModFormCharSpace_injective _ _) (congrArg Subtype.val h)

/-- The individual upper bound expressed in terms of the pole divisor of
the cleared powers and the degree of its local remainders. -/
theorem finrank_le_formula_of_clearedPower (K : CharacterKernel χ) (hk : 3 ≤ k)
    (hp : χ (-1) = (-1 : ℂ)^k) [Algebra.EssFiniteType ℂ F₀] [IsCurveOver ℂ F₀]
    [HasCanonicalDivisor (K := ℂ) (F := F₀)]
    (hg : (AlgebraicCurve.genus ℂ F₀ : ℚ) = gamma0Dimension N)
    {ω : KaehlerDifferential ℂ F₀} (hω : ω ≠ 0)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (C P : Divisor ℂ F₀)
    (hP : ∀ v, P v = v.ord (frickeCharacterPower E A)) (hPdeg : P.degree = 0)
    (hC : ∀ f : cuspFormsWithCharacter k χ,
      frickeCharacterPower E (cuspToModFormCharSpace k χ.toUnitHom f) ∈ LSpace C)
    (hdeg : (C.degree : ℚ) - (divisorRemainder (C+P) (12*n)).degree =
      (12*n : ℚ) * (eulerTerm k K.contains + gamma0Dimension N - 1)) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) ≤ formula k K.contains := by
  obtain ⟨Φ, hΦ, _⟩ := exists_cuspSections_divisorFloor E A hA C P hP hC
  apply finrank_le_formula_of_higher_divisor K k hk hp hg hω _ Φ hΦ
  have hd := degree_divisorFloor (C+P) (12*n)
  rw [map_add, hPdeg, add_zero] at hd
  have hq := congrArg (Int.cast : ℤ → ℚ) hd
  push_cast at hq
  rw [hdeg] at hq
  have hn : (12*n : ℚ) ≠ 0 := by positivity
  rw [hg]
  linarith only [mul_left_cancel₀ hn hq]

end WeightTwoCusps.CharacterDimension
