module

public import Dimension.Character.FrickePlaces
public import Dimension.Character.FrickeOrder
import Mathlib.Tactic

/-! # Pole bounds for cusp forms divided by powers of the discriminant -/

@[expose] public noncomputable section

open UpperHalfPlane AlgebraicCurve ModularCurve.LevelN Filter Topology
open scoped Manifold
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (K : Type*) [Field K] [Algebra ℂ K]
  [Algebra (ModularCurve.LevelN.ring N) K] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) K]
  [IsFractionRing (ModularCurve.LevelN.ring N) K]

/-- A Fricke fraction represented by a holomorphic function has no finite poles. -/
theorem frickeFraction_cleared_interior_nonneg (W : Place ℂ K) (hW : 0 ≤ W.ord (jK N K))
    {G : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    {a b : ModularCurve.LevelN.ring N} (ha : a ≠ 0) (hb : b ≠ 0) (h : G * b.val = a.val) :
    0 ≤ W.ord (algebraMap _ K a / algebraMap _ K b) := by
  obtain ⟨τ, rfl⟩ := exists_interior_frickePlace_of_ord_j_nonneg N K W hW
  obtain ⟨e, he, ho⟩ := exists_interior_frickeFraction_order N K τ
  have hba := analyticAt_ext N b.property τ
  have hbn := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hba.meromorphicAt).mp (by
    rw [hba.meromorphicOrderAt_eq, ← ordAt_cast N b.property (fun hz ↦ hb (Subtype.ext hz)) τ,
      ENat.map_natCast]
    simp)
  have hgerm : ((a.val / b.val) ∘ ofComplex) =ᶠ[𝓝[≠] (τ : ℂ)] G ∘ ofComplex := by
    filter_upwards [hbn] with z hz
    change b.val (ofComplex z) ≠ 0 at hz
    change a.val (ofComplex z) / b.val (ofComplex z) = G (ofComplex z)
    rw [← h, Pi.mul_apply, mul_div_cancel_right₀ _ hz]
  have hGa : AnalyticAt ℂ (G ∘ ofComplex) (τ : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hG).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have hp := hGa.meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr hgerm, ho a b ha hb] at hp
  have hm : (0 : ℤ) ≤ e * (analyticPlace N K τ).ord (algebraMap _ K a / algebraMap _ K b) :=
    by exact_mod_cast hp
  exact nonneg_of_mul_nonneg_right hm (by exact_mod_cast he)

/-- The order in the cusp chart of a Fricke fraction with bounded numerator
after multiplication by Δᵗ. -/
theorem ordInf_cleared_fraction {F : ℍ → ℂ} (hF : Good N F) (hF0 : F ≠ 0)
    (t : ℕ) {a b : ModularCurve.LevelN.ring N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (F / ModularForm.discriminant ^ t) * b.val = a.val) :
    ordInf N a.val - ordInf N b.val =
      (ordB N F : ℤ) - t * (ordB N ModularForm.discriminant : ℤ) := by
  obtain ⟨m, hm⟩ := exists_isBoundedAtImInfty_mul_pow N b.property
  have hc : a.val * ModularForm.discriminant ^ (m + t) =
      F * (b.val * ModularForm.discriminant ^ m) := by
    rw [← h]
    funext τ
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, pow_add]
    field_simp [ModularForm.discriminant_ne_zero τ]
  have hma : PB a.val (m + t) := by
    unfold PB
    rw [hc]
    exact hF.bdd.mul hm
  have ha' : a.val ≠ 0 := fun hz ↦ ha (Subtype.ext hz)
  have hb' : b.val ≠ 0 := fun hz ↦ hb (Subtype.ext hz)
  rw [ordInf_eq N a.property ha' hma, ordInf_eq N b.property hb' hm]
  unfold ordAux
  rw [hc, ordB_mul (castN_pos N) hF (good_of_PB N b.property hm) hF0
    ((mul_discriminant_pow_eq_zero_iff _ _).not.mpr hb')]
  push_cast
  ring

/-- A positive cusp order of the numerator improves the allowed pole order
at the canonical cusp strictly beyond the contribution of Δᵗ. -/
theorem frickeFraction_cleared_cusp_gt {F : ℍ → ℂ} (hF : Good N F) (hF0 : F ≠ 0)
    (hvan : cuspFunction N F 0 = 0) (t : ℕ)
    {a b : ModularCurve.LevelN.ring N} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (F / ModularForm.discriminant ^ t) * b.val = a.val) :
    t * (cuspPlace N K).ord (jK N K) <
      (cuspPlace N K).ord (algebraMap _ K a / algebraMap _ K b) := by
  obtain ⟨e, he, ho⟩ := exists_cusp_frickeFraction_order N K
  have hj₀ : jGen N ≠ 0 := by
    intro hz
    have hneg := ord_jK_neg N K
    simp [hz, Place.ord] at hneg
  have hj := ho (jGen N) 1 hj₀ one_ne_zero
  change ordInf N jAnalytic - ordInf N 1 = _ at hj
  rw [ordInf_jAnalytic, ordInf_one, sub_zero, map_one, div_one] at hj
  have hf := ho a b ha hb
  rw [ordInf_cleared_fraction N hF hF0 t ha hb h] at hf
  have hp : 0 < (ordB N F : ℤ) := by exact_mod_cast ordB_pos hF (castN_pos N) hF0 hvan
  apply lt_of_mul_lt_mul_left (a := (e : ℤ))
  · calc
      (e : ℤ) * (t * (cuspPlace N K).ord (jK N K)) =
          t * ((e : ℤ) * (cuspPlace N K).ord (jK N K)) := by ring
      _ = t * -(ordB N ModularForm.discriminant : ℤ) := by rw [hj]
      _ < (e : ℤ) * (cuspPlace N K).ord (algebraMap _ K a / algebraMap _ K b) := by
        rw [← hf]
        linarith
  · positivity

end WeightTwoCusps.CharacterDimension

