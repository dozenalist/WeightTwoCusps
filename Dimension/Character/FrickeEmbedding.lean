module

public import Dimension.Character.HigherDivisor
import Mathlib.Tactic

/-! # Embedding character forms into the function field of X₀(N)

An identity after clearing a Fricke denominator specifies a unique field element.
This makes division by a reference form into a linear map, even at points where
the reference form or a Fricke denominator vanishes.
-/

@[expose] public noncomputable section

open scoped MatrixGroups UpperHalfPlane
open CongruenceSubgroup UpperHalfPlane
open P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open scoped HolDiff

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

/-- The intermediate Fricke field fixed by the Γ₀(N) deck transformations. -/
def gamma0FrickeField : IntermediateField ℂ E :=
  IntermediateField.fixedField ((σHom N E).comp (Gamma0 N).subtype).range

local notation "R" => ModularCurve.LevelN.ring N

/-- The analytic function and the field element agree after clearing a nonzero
denominator. This relation retains the pointwise identity at denominator zeros. -/
def RepresentsFricke (g : ℍ → ℂ) (x : E) : Prop :=
  ∃ a b : R, b ≠ 0 ∧ g * b.val = a.val ∧ x = algebraMap R E a / algebraMap R E b

variable {N E}

omit [NeZero N] [Algebra ℂ E] [IsScalarTower ℂ R E] in
private theorem denom_ne {b : R} (hb : b ≠ 0) : algebraMap R E b ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hb

omit [NeZero N] [Algebra ℂ E] [IsScalarTower ℂ R E] in
theorem RepresentsFricke.unique {g : ℍ → ℂ} {x y : E}
    (hx : RepresentsFricke N E g x) (hy : RepresentsFricke N E g y) : x = y := by
  obtain ⟨a, b, hb, hg, rfl⟩ := hx
  obtain ⟨c, d, hd, hg', rfl⟩ := hy
  rw [div_eq_div_iff (denom_ne hb) (denom_ne hd), ← map_mul, ← map_mul]
  apply congrArg (algebraMap R E)
  apply Subtype.ext
  change a.val * d.val = c.val * b.val
  rw [← hg, ← hg']
  ring

theorem RepresentsFricke.add {g h : ℍ → ℂ} {x y : E}
    (hx : RepresentsFricke N E g x) (hy : RepresentsFricke N E h y) :
    RepresentsFricke N E (g + h) (x + y) := by
  obtain ⟨a, b, hb, hg, rfl⟩ := hx
  obtain ⟨c, d, hd, hh, rfl⟩ := hy
  refine ⟨a*d + c*b, b*d, mul_ne_zero hb hd, ?_, ?_⟩
  · change (g + h) * (b.val * d.val) = a.val * d.val + c.val * b.val
    rw [← hg, ← hh]
    ring
  · simp only [map_add, map_mul]
    rw [div_add_div _ _ (denom_ne (E := E) hb) (denom_ne (E := E) hd),
      mul_comm (algebraMap R E b) (algebraMap R E c)]

omit [NeZero N] [IsFractionRing R E] in
theorem RepresentsFricke.smul {g : ℍ → ℂ} {x : E}
    (hx : RepresentsFricke N E g x) (z : ℂ) : RepresentsFricke N E (z • g) (z • x) := by
  obtain ⟨a, b, hb, hg, rfl⟩ := hx
  refine ⟨z • a, b, hb, ?_, ?_⟩
  · change (z • g) * b.val = z • a.val
    rw [smul_mul_assoc, hg]
  · rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      mul_div_assoc]

variable {χ : DirichletCharacter ℂ N} {k : ℕ}

theorem representsFricke_formRatio (A f : modFormCharSpace (k : ℤ) χ.toUnitHom)
    (hA : A ≠ 0) : ∃ x : gamma0FrickeField N E, RepresentsFricke N E (formRatio A f) x.val := by
  obtain ⟨a, b, hb, hab⟩ := exists_frickeFraction_of_modForm_ratio k f.val A.val
    (fun h ↦ hA (Subtype.ext h))
  let x := algebraMap R E a / algebraMap R E b
  have hx : x ∈ gamma0FrickeField N E := by
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    rintro _ ⟨γ, rfl⟩
    apply frickeFraction_fixed_of_invariant E hb hab
    intro τ
    have h := congrFun (formRatio_invariant A f γ⁻¹) τ
    change formRatio A f ((γ : SL(2, ℤ))⁻¹ • τ) = formRatio A f τ
    simpa only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, Subgroup.coe_inv] using h
  exact ⟨⟨x, hx⟩, a, b, hb, hab, rfl⟩

variable (E) (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)

/-- The algebraic element represented by division by the chosen reference form. -/
def frickeRatioMap : modFormCharSpace (k : ℤ) χ.toUnitHom →ₗ[ℂ] gamma0FrickeField N E where
  toFun f := (representsFricke_formRatio (E := E) A f hA).choose
  map_add' f g := by
    apply Subtype.ext
    apply (representsFricke_formRatio (E := E) A (f+g) hA).choose_spec.unique
    rw [map_add]
    exact (representsFricke_formRatio (E := E) A f hA).choose_spec.add
      (representsFricke_formRatio (E := E) A g hA).choose_spec
  map_smul' z f := by
    apply Subtype.ext
    apply (representsFricke_formRatio (E := E) A (z • f) hA).choose_spec.unique
    rw [map_smul]
    exact (representsFricke_formRatio (E := E) A f hA).choose_spec.smul z

theorem represents_frickeRatioMap (f : modFormCharSpace (k : ℤ) χ.toUnitHom) :
    RepresentsFricke N E (formRatio A f) (frickeRatioMap E A hA f).val :=
  (representsFricke_formRatio (E := E) A f hA).choose_spec

theorem frickeRatioMap_injective : Function.Injective (frickeRatioMap E A hA) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨a, b, hb, hab, ha⟩ := represents_frickeRatioMap E A hA f
  rw [hf] at ha
  have haz : algebraMap R E a = 0 :=
    (div_eq_zero_iff.mp ha.symm).resolve_right (denom_ne hb)
  have ha0 : a = 0 := (IsFractionRing.injective R E) (haz.trans (map_zero _).symm)
  rw [ha0] at hab
  have hprod : (⇑f.val : ℍ → ℂ) * (⇑A.val * b.val) = 0 := by
    funext τ
    have h := congrFun hab τ
    change (f.val τ / A.val τ) * b.val τ = 0 at h
    change f.val τ * (A.val τ * b.val τ) = 0
    by_cases hn : A.val τ = 0
    · simp [hn]
    · rcases mul_eq_zero.mp h with h | h
      · simp [(div_eq_zero_iff.mp h).resolve_right hn]
      · simp [h]
  have hd := HolDiff.mdifferentiable_of_mem N b.property
  have hn : (⇑A.val : ℍ → ℂ) * b.val ≠ 0 := fun h ↦
    ((UpperHalfPlane.mul_eq_zero_iff A.val.holo' hd).mp h).elim
      (fun hz ↦ hA (Subtype.ext (DFunLike.coe_injective hz))) (fun hz ↦ hb (Subtype.ext hz))
  have hz := ((UpperHalfPlane.mul_eq_zero_iff f.val.holo' (A.val.holo'.mul hd)).mp hprod).resolve_right hn
  exact Subtype.ext (DFunLike.coe_injective hz)

end WeightTwoCusps.CharacterDimension
