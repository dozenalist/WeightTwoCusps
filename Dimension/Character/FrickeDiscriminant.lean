module

public import Dimension.Character.FrickeCorrections
public import Dimension.Character.FrickeCuspCount
import Mathlib.Tactic

/-! # The local corrections in weights divisible by twelve for the principal character

The reference form Δᵘ trivializes the cleared power. Every interior remainder
vanishes and each pole of j contributes exactly 12φ(N)−1.
-/

@[expose] public noncomputable section
open AlgebraicCurve CongruenceSubgroup
open scoped MatrixGroups
open scoped P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN.HolDiff
namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]
local notation "n" => Fintype.card (ZMod N)ˣ
local notation "F₀" => (gamma0FrickeField N E)

private theorem exists_discriminant_reference (N u : ℕ) [NeZero N] :
    ∃ A : modFormCharSpace (((12*u : ℕ) : ℤ)) (1 : DirichletCharacter ℂ N).toUnitHom,
      ⇑A.val = ModularForm.discriminant ^ u := by
  have hc : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by ext; simp
  rw [hc]
  let D := (CuspForm.discriminant : ModularForm 𝒮ℒ 12).pow u
  let G := ModularForm.mcast (by push_cast; ring : (u : ℤ)*12 = ((12*u : ℕ) : ℤ)) D
  refine ⟨(TauCeti.modFormCharSpaceOneEquiv N _).symm (ModularForm.restrict (Subgroup.map_le_range _ _) G), ?_⟩
  rw [TauCeti.coe_modFormCharSpaceOneEquiv_symm_apply]
  change ⇑G = _
  rw [show ⇑G = ⇑D from ModularForm.coe_mcast ..]
  exact ModularForm.coe_pow _ _

theorem characterRemainderDegree_principal_twelve (u : ℕ)
    (A : modFormCharSpace (((12*u : ℕ) : ℤ)) (1 : DirichletCharacter ℂ N).toUnitHom) (hA : A ≠ 0) :
    characterRemainderDegree E A hA = ((12*n : ℤ)-1) *
      Nat.card {v : Place ℂ F₀ // v.ord (gamma0FrickeJ N E) < 0} := by
  obtain ⟨D, hD⟩ := exists_discriminant_reference N u
  have hD0 : D ≠ 0 := by
    intro hz
    have h := congrFun hD UpperHalfPlane.I
    rw [hz] at h
    exact (pow_ne_zero u (ModularForm.discriminant_ne_zero _)) h.symm
  have hpow : frickeCharacterPower E D = 1 := by
    apply Subtype.ext
    apply (represents_frickeCharacterPower E D).unique
    refine ⟨1, 1, one_ne_zero, ?_, by simp⟩
    funext τ
    change D.val τ ^ (12*n) / ModularForm.discriminant τ ^ (12*u*n) * 1 = 1
    rw [congrFun hD τ, Pi.pow_apply, ← pow_mul, show u*(12*n) = 12*u*n by ring,
      div_self (pow_ne_zero _ (ModularForm.discriminant_ne_zero _)), mul_one]
  rw [characterRemainderDegree_independent E A D hA hD0]
  let j := gamma0FrickeJ N E
  have hj := (gamma0FrickeJ_transcendental N E).ne_zero
  have hR : divisorRemainder (frickeCuspPoleBound (N := N) E (12*u) +
      ordDivisor _ (frickeCharacterPower_ne_zero E D hD0)) (12*n) =
      ((12*n : ℤ)-1) • reducedPoleDivisor hj := by
    ext v
    simp only [divisorRemainder, frickeCuspPoleBound, cuspPoleBound, reducedPoleDivisor,
      Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.add_apply, ordDivisor_apply,
      hpow, Place.ord_one, add_zero, smul_eq_mul]
    split_ifs with hv
    · rw [mul_one]
      have hm : (0 : ℤ) < 12*n := by positivity
      push_cast
      have he : -(12*(u : ℤ)*n*v.ord (gamma0FrickeJ N E))-1 =
          ((12*n : ℤ)-1) + (12*n : ℤ)*(-(u : ℤ)*v.ord (gamma0FrickeJ N E)-1) := by ring
      rw [he, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    · simp
  change Divisor.degree _ = _
  rw [hR, map_zsmul, smul_eq_mul, reducedPoleDivisor_degree]

/-- In weights divisible by twelve the full arithmetic correction identity
holds for the principal character, at every positive level. -/
theorem fricke_corrections_principal_twelve (u : ℕ)
    (A : modFormCharSpace (((12*u : ℕ) : ℤ)) (1 : DirichletCharacter ℂ N).toUnitHom) (hA : A ≠ 0) :
    FrickeCorrectionIdentity E (CharacterKernel.trivial N) A hA := by
  rw [FrickeCorrectionIdentity, characterRemainderDegree_principal_twelve E u A hA,
    gamma0Fricke_poleCount, ellipticTwo_trivial, ellipticThree_trivial, cuspTerm_trivial]
  have h4 : (12*u)%4 = 0 := Nat.mod_eq_zero_of_dvd ⟨3*u, by ring⟩
  have h3 : (12*u)%3 = 0 := Nat.mod_eq_zero_of_dvd ⟨4*u, by ring⟩
  simp only [gammaFour, gammaThree, h4, h3, ite_true]
  push_cast
  ring

end WeightTwoCusps.CharacterDimension
