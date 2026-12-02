module

public import Dimension.Character.FrickeModel
public import Dimension.Character.CharacterDivisor
public import Dimension.FLT.P2M.Sol.S_WLight_levelOne_hauptmodul_package

/-! # Principal-character reference forms built from E₄ and E₆ -/

@[expose] public noncomputable section

open AlgebraicCurve ModularCurve.LevelN UpperHalfPlane
open scoped MatrixGroups ModularForm
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open scoped P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN.HolDiff

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]

local notation "n" => Fintype.card (ZMod N)ˣ
local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E

private theorem eisenstein_coordinate (z : ℍ) :
    jAnalytic z * ModularForm.discriminant z = ModularForm.E₄ z ^ 3 ∧
      (jAnalytic z - 1728) * ModularForm.discriminant z = ModularForm.E₆ z ^ 2 := by
  have h₄ := div_mul_cancel₀ (ModularForm.E₄ z ^ 3) (ModularForm.discriminant_ne_zero z)
  change jAnalytic z * ModularForm.discriminant z = _ at h₄
  have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
  refine ⟨h₄, ?_⟩
  linear_combination h₄ - 1728 * hΔ

/-- E₄ᵃE₆ᵇ defines a nonzero principal-character reference with explicitly known cleared function. -/
theorem exists_eisenstein_reference (a b : ℕ) :
    ∃ A : modFormCharSpace (((4*a+6*b : ℕ) : ℤ)) (1 : DirichletCharacter ℂ N).toUnitHom,
      A ≠ 0 ∧ frickeCharacterPower E A = J^(4*a*n) * (J - algebraMap ℂ L 1728)^(6*b*n) := by
  let k := 4*a+6*b
  obtain ⟨A,hA⟩ : ∃ A : modFormCharSpace ((k : ℕ) : ℤ) (1 : DirichletCharacter ℂ N).toUnitHom,
      ⇑A.val = (⇑ModularForm.E₄ : ℍ → ℂ)^a * (⇑ModularForm.E₆ : ℍ → ℂ)^b := by
    have hc : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by ext; simp
    rw [hc]
    let D := (ModularForm.E₄.pow a).mul (ModularForm.E₆.pow b)
    let G := ModularForm.mcast (by dsimp [k]; push_cast; ring :
      (a : ℤ)*4 + b*6 = (k : ℤ)) D
    refine ⟨(TauCeti.modFormCharSpaceOneEquiv N _).symm (ModularForm.restrict (Subgroup.map_le_range _ _) G), ?_⟩
    rw [TauCeti.coe_modFormCharSpaceOneEquiv_symm_apply]
    change ⇑G = _
    rw [show ⇑G = ⇑D from ModularForm.coe_mcast ..]
    simp only [D, ModularForm.coe_mul, ModularForm.coe_pow]
  have hAp (z : ℍ) : A.val z = ModularForm.E₄ z ^ a * ModularForm.E₆ z ^ b := congrFun hA z
  have hnA : A ≠ 0 := by
    obtain ⟨τ,hτ⟩ := P2MW.S_WLight_levelOne_hauptmodul_package.WLight.j_surjective 1
    change jAnalytic τ = 1 at hτ
    obtain ⟨h₄,h₆⟩ := eisenstein_coordinate τ
    have hD := ModularForm.discriminant_ne_zero τ
    have he4 : ModularForm.E₄ τ ≠ 0 := by
      intro hz; rw [hτ, hz, one_mul] at h₄; exact hD (by simpa using h₄)
    have he6 : ModularForm.E₆ τ ≠ 0 := by
      intro hz
      rw [hτ,hz] at h₆
      norm_num at h₆
      exact hD h₆
    intro hz
    have ha := hAp τ
    rw [hz] at ha
    exact mul_ne_zero (pow_ne_zero _ he4) (pow_ne_zero _ he6) ha.symm
  refine ⟨A,hnA,Subtype.ext ?_⟩
  apply (represents_frickeCharacterPower E A).unique
  let R := ring N
  let s : R := jGen N - algebraMap ℂ R 1728
  refine ⟨(jGen N)^(4*a*n) * s^(6*b*n), 1, one_ne_zero, ?_, ?_⟩
  · funext z
    change (A.val z^(12*n) / ModularForm.discriminant z^(k*n)) * 1 =
      jAnalytic z^(4*a*n) * (jAnalytic z - 1728)^(6*b*n)
    rw [mul_one, div_eq_iff (pow_ne_zero _ (ModularForm.discriminant_ne_zero z)), hAp z, mul_pow,
      ← pow_mul, ← pow_mul, show a*(12*n) = 3*(4*a*n) by ring,
      show b*(12*n) = 2*(6*b*n) by ring, pow_mul (ModularForm.E₄ z) 3,
      pow_mul (ModularForm.E₆ z) 2,
      ← (eisenstein_coordinate z).1, ← (eisenstein_coordinate z).2, mul_pow, mul_pow,
      show k*n = 4*a*n + 6*b*n by dsimp [k]; ring, pow_add]
    ring
  · change ((J : E) ^ (4*a*n)) * (((J : E) - algebraMap ℂ E 1728) ^ (6*b*n)) = _
    simp only [map_one, div_one, map_mul, map_pow, s, map_sub]
    change _ = (jK N E)^(4*a*n) * (jK N E - algebraMap (ring N) E (algebraMap ℂ (ring N) 1728))^(6*b*n)
    rw [← IsScalarTower.algebraMap_apply]
    rfl

end WeightTwoCusps.CharacterDimension

