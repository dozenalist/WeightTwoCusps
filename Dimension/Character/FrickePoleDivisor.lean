module

public import Dimension.Character.CharacterDivisor
public import Dimension.Character.FrickeModel
public import Dimension.Character.LowerBoundDivisor
public import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_Place_exists_restrict_eq
import Mathlib.Tactic

/-! # The cusp condition in the Γ₀ Fricke field

At a pole of j a cusp form gives a strict inequality, whereas holomorphy
suffices at every finite j-value. These conditions are invariant under finite
pullback because the ramification index multiplies both sides.
-/

@[expose] public noncomputable section

open AlgebraicCurve
namespace WeightTwoCusps.CharacterDimension

section Divisors
variable {F : Type*} [Field F] [Algebra ℂ F] [HasPrincipalDivisors ℂ F]

/-- At each pole of j of order w, allow a pole of order at most tw−1. -/
def cuspPoleBound {j : F} (hj : j ≠ 0) (t : ℕ) : Divisor ℂ F :=
  (ordDivisor j hj).mapRange (fun o : ℤ ↦ if o < 0 then -((t : ℤ) * o) - 1 else 0) (by simp)

theorem mem_cuspPoleBound_iff {x j : F} (hx : x ≠ 0) (hj : j ≠ 0) (t : ℕ) :
    x ∈ LSpace (cuspPoleBound hj t) ↔ ∀ v : Place ℂ F,
      (0 ≤ v.ord j → 0 ≤ v.ord x) ∧ (v.ord j < 0 → (t : ℤ) * v.ord j < v.ord x) := by
  simp only [LSpace, mem_riemannRochSpace_iff, hx, false_or]
  apply forall_congr'
  intro v
  simp only [cuspPoleBound, Finsupp.mapRange_apply, ordDivisor_apply]
  split_ifs <;> omega

/-- The cusp condition may be tested after pullback to any finite separable cover. -/
theorem mem_cuspPoleBound_of_cover (E : Type*) [Field E] [Algebra ℂ E] [Algebra F E]
    [IsScalarTower ℂ F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {j x : F} (hj : j ≠ 0) (t : ℕ)
    (h : ∀ W : Place ℂ E,
      (0 ≤ W.ord (algebraMap F E j) → 0 ≤ W.ord (algebraMap F E x)) ∧
      (W.ord (algebraMap F E j) < 0 →
        (t : ℤ) * W.ord (algebraMap F E j) < W.ord (algebraMap F E x))) :
    x ∈ LSpace (cuspPoleBound hj t) := by
  by_cases hx : x = 0
  · simp [hx]
  apply (mem_cuspPoleBound_iff hx hj t).mpr
  intro v
  obtain ⟨W, rfl⟩ := Place.exists_restrict_eq (M := E) v
  have he : (0 : ℤ) < W.ramificationIndex F := by exact_mod_cast W.ramificationIndex_pos (F := F)
  have hh := h W
  rw [W.ord_restrict j, W.ord_restrict x] at hh
  constructor
  · intro hreg
    exact nonneg_of_mul_nonneg_right (hh.1 (mul_nonneg he.le hreg)) he
  · intro hpole
    have hs := hh.2 (mul_neg_of_pos_of_neg he hpole)
    rw [mul_left_comm] at hs
    exact (mul_lt_mul_iff_right₀ he).mp hs

end Divisors

variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]
variable {χ : DirichletCharacter ℂ N} {k : ℕ}
local notation "n" => Fintype.card (ZMod N)ˣ
local notation "F₀" => (gamma0FrickeField N E)

def frickeCuspPoleBound (k : ℕ) : Divisor ℂ F₀ :=
  cuspPoleBound (gamma0FrickeJ_transcendental N E).ne_zero (k*n)

def characterSectionDivisor (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) : Divisor ℂ F₀ :=
  divisorFloor (frickeCuspPoleBound (N := N) E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)

/-- Local corrections are intrinsic to the weight and character. Changing the
reference adds a multiple of 12φ(N) at every place. -/
theorem character_remainder_independent (C : Divisor ℂ F₀)
    (A B : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (hB : B ≠ 0) :
    divisorRemainder (C + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n) =
    divisorRemainder (C + ordDivisor _ (frickeCharacterPower_ne_zero E B hB)) (12*n) := by
  have hx : frickeRatioMap E A hA B ≠ 0 := fun hz ↦ hB ((frickeRatioMap_injective E A hA)
    (hz.trans (map_zero _).symm))
  ext v
  have h := congrArg v.ord (frickeRatioMap_pow_mul E A B hA)
  rw [v.ord_mul (pow_ne_zero _ hx) (frickeCharacterPower_ne_zero E A hA)] at h
  have hpow := v.ord_zpow (frickeRatioMap E A hA B) ((12*n : ℕ) : ℤ)
  rw [zpow_natCast] at hpow
  rw [hpow] at h
  simp only [divisorRemainder, Finsupp.mapRange_apply, Finsupp.add_apply, ordDivisor_apply, ← h]
  rw [← add_left_comm, add_comm (_ * _), Int.add_mul_emod_self_left]

local instance : HasCanonicalDivisor (K := ℂ) (F := F₀) := hasCanonicalDivisor_of_isCurveOver

theorem finrank_le_formula_of_fricke_remainders (K : CharacterKernel χ) (hk : 3 ≤ k)
    (hp : χ (-1) = (-1 : ℂ)^k)
    (hg : (AlgebraicCurve.genus ℂ F₀ : ℚ) = gamma0Dimension N)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (hC : ∀ f : cuspFormsWithCharacter k χ,
      frickeCharacterPower E (cuspToModFormCharSpace k χ.toUnitHom f) ∈ LSpace (frickeCuspPoleBound E k))
    (hdeg : ((frickeCuspPoleBound (N := N) E k).degree : ℚ) -
      (divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)).degree =
      (12*n : ℚ) * (eulerTerm k K.contains + gamma0Dimension N - 1)) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) ≤ formula k K.contains := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : KaehlerDifferential ℂ F₀)
  exact finrank_le_formula_of_clearedPower E K hk hp hg hω A hA _ _
    (ordDivisor_apply _ _) (ordDivisor_degree _ _) hC hdeg

end WeightTwoCusps.CharacterDimension
