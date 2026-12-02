module

public import Dimension.Character.FrickeSimpleZeros
public import Dimension.Character.FrickeEisensteinReference
public import Dimension.Character.FrickeSectionEquiv

/-! # The principal-character dimension formula at higher even weights

The reference E₄ᵃE₆ᵇ has cleared power j^{4aφ(N)}(j−1728)^{6bφ(N)}.
Its remainders are supported at cusps and at simple zeros of the two elliptic fibres.
-/

@[expose] public noncomputable section

open AlgebraicCurve ModularCurve.LevelN CongruenceSubgroup
open scoped P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN.HolDiff
namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]

local notation "n" => Fintype.card (ZMod N)ˣ
local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E

private theorem elliptic_emod (p d l : ℕ) (hd : 0 < d) (o : ℤ)
    (ho : o = 0 ∨ o = 1 ∨ o = p) (hp : 1 < p) :
    ((d : ℤ)*l*o) % ((d : ℤ)*p) = if o = 1 then (d : ℤ)*(l%p : ℕ) else 0 := by
  rcases ho with rfl | rfl | rfl
  · simp
  · rw [mul_one, ite_eq_left rfl, Int.mul_emod_mul_of_pos _ _ (by exact_mod_cast hd)]
    norm_cast
  · have hn : (p : ℤ) ≠ 1 := by omega
    rw [ite_eq_right hn, mul_right_comm]
    exact Int.emod_eq_zero_of_dvd (dvd_mul_right ..)

private theorem principal_local_remainder (a b t : ℕ) (hn : 0 < t) (u v : ℤ)
    (huv : min u 0 = min v 0) (hsep : min u v ≤ 0)
    (hu : 0 < u → u = 1 ∨ u = 3) (hv : 0 < v → v = 1 ∨ v = 2) :
    ((if u < 0 then -((4*a+6*b : ℕ) : ℤ)*t*u - 1 else 0) +
      ((4*a*t : ℕ) : ℤ)*u + ((6*b*t : ℕ) : ℤ)*v) % (12*t : ℤ) =
      ((12*t : ℤ)-1)*(if u < 0 then 1 else 0) +
      ((4*t : ℤ)*(a%3 : ℕ))*(if u = 1 then 1 else 0) +
      ((6*t : ℤ)*(b%2 : ℕ))*(if v = 1 then 1 else 0) := by
  have hpos : 0 < (12*t : ℤ) := by positivity
  by_cases hneg : u < 0
  · have hev : v = u := by omega
    subst v
    simp only [ite_eq_left hneg, ite_eq_right (by omega : u ≠ 1), mul_one, mul_zero, add_zero]
    push_cast
    have he : (-1 : ℤ) % (12*t) = 12*t-1 := by
      conv_lhs => lhs; rw [show (-1 : ℤ) = (12*t-1)+(12*t)*(-1) by ring]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    convert he using 1
    congr 1
    ring
  have hu0 : 0 ≤ u := by omega
  have hv0 : 0 ≤ v := by omega
  have hcases {o : ℤ} {p : ℕ} (h₀ : 0 ≤ o) (h : 0 < o → o = 1 ∨ o = p) :
      o = 0 ∨ o = 1 ∨ o = p := by rcases h₀.eq_or_lt with h'|h'; exact Or.inl h'.symm; exact Or.inr (h h')
  have h₃ := elliptic_emod 3 (4*t) a (by positivity) u (hcases hu0 hu) (by decide)
  have h₂ := elliptic_emod 2 (6*t) b (by positivity) v (hcases hv0 hv) (by decide)
  simp only [ite_eq_right hneg, zero_add, mul_zero]
  rcases (show u = 0 ∨ v = 0 by omega) with hz|hz
  · subst u
    simp only [Int.reduceEq, ite_false, mul_zero, zero_add]
    push_cast at h₂ ⊢
    rw [show (6 : ℤ)*b*t*v = (6*t)*b*v by ring, show (12 : ℤ)*t = 6*t*2 by ring, h₂]
    split_ifs <;> ring
  · subst v
    simp only [Int.reduceEq, ite_false, mul_zero, add_zero]
    push_cast at h₃ ⊢
    rw [show (4 : ℤ)*a*t*u = (4*t)*a*u by ring, show (12 : ℤ)*t = 4*t*3 by ring, h₃]
    split_ifs <;> ring

theorem characterRemainderDegree_principal (hN : 2 ≤ N) (a b : ℕ)
    (A : modFormCharSpace (((4*a+6*b : ℕ) : ℤ)) (1 : DirichletCharacter ℂ N).toUnitHom) (hA : A ≠ 0) :
    characterRemainderDegree E A hA = ((12*n : ℤ)-1) * gamma0CuspCount N +
      ((4*n : ℤ)*(a%3 : ℕ))*gamma0EllipticThreeCount N +
      ((6*n : ℤ)*(b%2 : ℕ))*gamma0EllipticTwoCount N := by
  obtain ⟨D,hD,hpow⟩ := exists_eisenstein_reference N E a b
  rw [characterRemainderDegree_independent E A D hA hD]
  let hJ := (gamma0FrickeJ_transcendental N E).ne_zero
  let hS := gamma0FrickeJ_sub_ne_zero N E 1728
  have hR : divisorRemainder (frickeCuspPoleBound (N := N) E (4*a+6*b) +
      ordDivisor _ (frickeCharacterPower_ne_zero E D hD)) (12*n) =
      ((12*n : ℤ)-1) • reducedPoleDivisor hJ +
      ((4*n : ℤ)*(a%3 : ℕ)) • simpleZeroDivisor hJ + ((6*n : ℤ)*(b%2 : ℕ)) • simpleZeroDivisor hS := by
    ext v
    have hs := ord_shift_by_constant hJ v (by norm_num : (1728 : ℂ) ≠ 0) hS
    have he := gamma0FrickeJ_elliptic_orders N E hN v
    have ho (x : L) (k : ℕ) : v.ord (x^k) = (k : ℤ)*v.ord x := by
      simpa only [zpow_natCast] using v.ord_zpow x (k : ℤ)
    simp only [divisorRemainder, frickeCuspPoleBound, cuspPoleBound, reducedPoleDivisor,
      Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, simpleZeroDivisor_apply,
      smul_eq_mul, ordDivisor_apply, hpow, v.ord_mul (pow_ne_zero _ hJ) (pow_ne_zero _ hS), ho]
    convert principal_local_remainder a b n Fintype.card_pos (v.ord J) (v.ord (J - algebraMap ℂ L 1728))
      hs.1 hs.2 he.1 he.2 using 1
    push_cast
    split_ifs <;> ring_nf
  change Divisor.degree _ = _
  rw [hR, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, reducedPoleDivisor_degree,
    gamma0Fricke_poleCount, (gamma0FrickeJ_simpleZeroDegrees N E hN).1, (gamma0FrickeJ_simpleZeroDegrees N E hN).2]
  rfl

include E in
/-- The individual principal-character formula for weights 4a+6b at every level ≥2. -/
theorem finrank_eq_formula_principal_eisenstein (hN : 2 ≤ N) (a b : ℕ) (hk : 3 ≤ 4*a+6*b) :
    (Module.finrank ℂ (cuspFormsWithCharacter (4*a+6*b : ℕ) (1 : DirichletCharacter ℂ N)) : ℚ) =
      formula (4*a+6*b) (CharacterKernel.trivial N).contains := by
  obtain ⟨A,hA,_⟩ := exists_eisenstein_reference N E a b
  have hp : (1 : DirichletCharacter ℂ N) (-1) = (-1 : ℂ) ^ (4*a+6*b) := by
    rw [MulChar.one_apply isUnit_neg_one, pow_add, pow_mul (-1 : ℂ) 4, pow_mul (-1 : ℂ) 6]
    norm_num
  apply finrank_eq_formula_of_fricke_corrections E (CharacterKernel.trivial N) hk hp A hA
  rw [FrickeCorrectionIdentity, characterRemainderDegree_principal N E hN a b A hA,
    gamma0Fricke_poleCount, ellipticTwo_trivial, ellipticThree_trivial, cuspTerm_trivial]
  have h₃ : (4*a+6*b)%3 = a%3 := by omega
  have h₄ : (4*a+6*b)%4 = 2*(b%2) := by omega
  have ha := Nat.mod_lt a (by decide : 0 < 3)
  have hb := Nat.mod_lt b (by decide : 0 < 2)
  simp only [gammaFour, gammaThree, h₃, h₄]
  interval_cases a%3 <;> interval_cases b%2 <;> push_cast <;> norm_num <;> ring

/-- For the principal character the executable formula computes the dimension
at every positive level and every weight at least two. -/
theorem finrank_eq_cuspDim_principal (k : ℕ) (hk : 2 ≤ k)
    (K : CharacterKernel (1 : DirichletCharacter ℂ N)) :
    Module.finrank ℂ (cuspFormsWithCharacter k (1 : DirichletCharacter ℂ N)) = cuspDim k hk K := by
  by_cases hN : N = 1
  · subst N
    exact finrank_eq_cuspDim_levelOne K k hk
  by_cases h2 : k = 2
  · subst k
    exact finrank_eq_cuspDim_weightTwo_trivial K
  by_cases hEven : Even k
  · obtain ⟨m,hm⟩ := hEven
    obtain ⟨a,b,hab⟩ : ∃ a b : ℕ, k = 4*a+6*b := by
      by_cases h4 : k%4 = 0
      · exact ⟨k/4, 0, by omega⟩
      · exact ⟨(k-6)/4, 1, by omega⟩
    have hp := NeZero.pos N
    have hq := finrank_eq_formula_principal_eisenstein N (FractionRing (ring N)) (by omega) a b (by omega)
    rw [← hab] at hq
    rw [cuspDim, formula_independent_of_kernel k K (CharacterKernel.trivial N), ← hq, Nat.floor_natCast]
  · apply finrank_eq_cuspDim_of_parity K k hk
    rw [MulChar.one_apply isUnit_neg_one, (Nat.not_even_iff_odd.mp hEven).neg_one_pow]
    norm_num

end WeightTwoCusps.CharacterDimension

