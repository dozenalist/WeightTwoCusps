module

public import Dimension.Character.FrickeGenus
public import Dimension.Character.FrickeField
import Mathlib.Tactic.LinearCombination

/-! # Descent of weight-two differentials along the Fricke deck action

Write a holomorphic differential as `u dj`. Its coefficient `u` is a
meromorphic function on the full-level curve. The invariant differential
`dj` makes slash invariance of its analytic realization equivalent to
fixedness of `u` under the corresponding field automorphism.
-/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm Manifold
open AlgebraicCurve ModularCurve.LevelN UpperHalfPlane
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_cuspForm_injective.ModularCurve.LevelN.CuspFormAssembly
open P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN
open P2MW.S_ModularCurve_LevelN_isZeroAtImInfty_slash_of_mem_regularDifferentials.ModularCurve.LevelN
open P2MW.S_ModularCurve_LevelN_slash_eq_self_of_mem_Gamma_of_mul_eq.ModularCurve.LevelN

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]

private theorem dj_span :
    Submodule.span E {KaehlerDifferential.D ℂ E (jK N E)} = ⊤ := by
  obtain ⟨_, _, _, _, _, _, hfd, _, _⟩ := exists_monoidHom_algEquiv_fixedField_eq_adjoin N E
  let _ := hfd
  exact KaehlerDifferential.span_D_eq_top_of_transcendental ℂ _ (transcendental_jK N E)

theorem exists_unique_djCoeff (ω : Ω[E⁄ℂ]) :
    ∃! u : E, u • KaehlerDifferential.D ℂ E (jK N E) = ω := by
  obtain ⟨_, _, _, _, _, _, hfd, _, _⟩ := exists_monoidHom_algEquiv_fixedField_eq_adjoin N E
  let _ := hfd
  have h := KaehlerDifferential.D_ne_zero_of_transcendental ℂ _ (transcendental_jK N E)
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp ((dj_span N E).symm ▸ Submodule.mem_top : ω ∈ _)
  exact ⟨u, hu, fun y hy ↦ smul_left_injective E h (hy.trans hu.symm)⟩

/-- The coefficient of a rational differential relative to `dj`. -/
def frickeDjCoeff (ω : Ω[E⁄ℂ]) : E := (exists_unique_djCoeff N E ω).choose

theorem frickeDjCoeff_spec (ω : Ω[E⁄ℂ]) :
    frickeDjCoeff N E ω • KaehlerDifferential.D ℂ E (jK N E) = ω :=
  (exists_unique_djCoeff N E ω).choose_spec.1

private def jDerivative (τ : ℍ) := deriv (jAnalytic ∘ ofComplex) (τ : ℂ)

private theorem jDerivative_slash (g : SL(2, ℤ)) (τ : ℍ) :
    jDerivative (g • τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ (-2 : ℤ) =
      jDerivative τ := by
  have h := CuspVanish.deriv_up_precomp 1 g (jAnalytic_mem 1) τ
  have hj : CuspVanish.precomp g jAnalytic = jAnalytic := funext (CuspVanish.jAnalytic_smul g)
  rw [hj] at h
  exact h.symm

private theorem eval_djCoeff (ω : regularDifferentials ℂ E) (a b : ring N)
    (hb : (b : ℍ → ℂ) ≠ 0)
    (hab : frickeDjCoeff N E ω = algebraMap _ E a / algebraMap _ E b) (τ : ℍ) :
    Ψ N E ω τ * b.val τ = a.val τ * jDerivative τ := by
  have hω := (frickeDjCoeff_spec N E ω).symm
  rw [hab] at hω
  have h := (Ψ_spec N E).2.2 ω a.val b.val (jGen N).val (1 : ℍ → ℂ)
    a.property b.property (jGen N).property (ring N).one_mem hb one_ne_zero
    (by simpa only [show (⟨1, (ring N).one_mem⟩ : ring N) = 1 from rfl, map_one, div_one] using hω) τ
  simpa [jDerivative, Function.comp_def] using h

/-- The analytic weight-two form is slash invariant precisely when the
coefficient of its algebraic differential in the basis `dj` is fixed. -/
theorem fricke_slash_eq_iff_djCoeff_fixed (ω : regularDifferentials ℂ E) (γ : SL(2, ℤ)) :
    (⇑(Φ N E ω) ∣[(2 : ℤ)] γ⁻¹) = ⇑(Φ N E ω) ↔
      σHom N E γ (frickeDjCoeff N E ω) = frickeDjCoeff N E ω := by
  classical
  obtain ⟨⟨a, b⟩, hb, hab'⟩ := HolDiff.exists_rep N E (frickeDjCoeff N E ω)
  have hab := hab'.symm
  have hbE : algebraMap _ E b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr (fun h ↦ hb (congrArg Subtype.val h))
  let ar := ρHom N γ a
  let br := ρHom N γ b
  have hbr : br ≠ 0 := (map_ne_zero_iff _ (ρHom N γ).injective).mpr
    (fun h ↦ hb (congrArg Subtype.val h))
  have hbrE := (map_ne_zero_iff _ (IsFractionRing.injective _ E)).mpr hbr
  rw [hab, map_div₀, σHom_algebraMap, σHom_algebraMap, div_eq_div_iff hbrE hbE, ← map_mul, ← map_mul,
    (IsFractionRing.injective _ E).eq_iff]
  change (Ψ N E ω ∣[(2 : ℤ)] γ⁻¹) = Ψ N E ω ↔ ar * b = a * br
  have h₁ := eval_djCoeff N E ω a b hb hab
  have h₂ (τ : ℍ) : (Ψ N E ω ∣[(2 : ℤ)] γ⁻¹) τ * br.val τ = ar.val τ * jDerivative τ := by
    rw [ModularForm.SL_slash_apply]
    change Ψ N E ω (γ⁻¹ • τ) * _ * b.val (γ⁻¹ • τ) = a.val (γ⁻¹ • τ) * jDerivative τ
    rw [mul_right_comm, h₁, mul_assoc]
    exact congrArg (a.val (γ⁻¹ • τ) * ·) (jDerivative_slash γ⁻¹ τ)
  constructor
  · intro h
    rw [h] at h₂
    by_contra hne
    let p := ar * b - a * br
    have hp : p.val ≠ 0 := fun h ↦ hne (sub_eq_zero.mp (Subtype.ext h))
    have hz := WeightTwo.eq_zero_of_mul_eq_zero N ((Ψ_spec N E).2.1 ω) p.property hp (fun τ ht ↦ by
      apply (mul_eq_zero.mp (show Ψ N E ω τ * p.val τ = 0 by
        change _ * (ar.val τ * b.val τ - a.val τ * br.val τ) = 0
        linear_combination ar.val τ * h₁ τ - a.val τ * h₂ τ)).resolve_right ht)
    have hzω : ω = 0 := (Ψ_spec N E).1 (hz.trans (map_zero _).symm)
    have hd := frickeDjCoeff_spec N E ω
    rw [hzω] at hd
    have h0 : frickeDjCoeff N E 0 = 0 := (exists_unique_djCoeff N E 0).unique hd (zero_smul _ _)
    rw [hzω] at hab
    have haE := (div_eq_zero_iff.mp ((hab.symm.trans h0))).resolve_right hbE
    have ha : a = 0 := (map_eq_zero_iff _ (IsFractionRing.injective _ E)).mp haE
    simp [ar, ha] at hne
  · intro h
    have hp : (b * br).val ≠ 0 := fun h ↦
      (HolDiff.mul_ne_zero_of_mem N b.property br.property hb
        (fun hb' ↦ hbr (Subtype.ext hb'))) h
    apply sub_eq_zero.mp
    apply WeightTwo.eq_zero_of_mul_eq_zero N (((Ψ_spec N E).2.1 ω).slash 2 _ |>.sub ((Ψ_spec N E).2.1 ω))
      (b * br).property hp
    intro τ ht
    have hc := congrArg (fun r : ring N ↦ r.val τ) h
    change ar.val τ * b.val τ = a.val τ * br.val τ at hc
    change b.val τ * br.val τ ≠ 0 at ht
    apply (mul_eq_zero.mp ?_).resolve_right ht
    change (_ - _) * (b.val τ * br.val τ) = 0
    linear_combination b.val τ * h₂ τ - br.val τ * h₁ τ + jDerivative τ * hc

end WeightTwoCusps.CharacterDimension
