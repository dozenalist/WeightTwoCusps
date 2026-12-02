module

public import Dimension.Character.FrickeEllipticOrders
import Mathlib.Tactic

/-! # The elliptic root sums for arbitrary nebentypus -/

@[expose] public noncomputable section

open UpperHalfPlane
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound
  (rho rho_sq)

namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {k : ℕ}

private theorem root_card (P : ZMod N → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ((Finset.range N).filter fun i : ℕ ↦ P (i : ZMod N)).card := by
  symm
  apply Finset.card_bij (fun (i : ℕ) _ ↦ (i : ZMod N))
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro a ha b hb hab
    have hav := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hbv := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hav, Nat.mod_eq_of_lt hbv] using congrArg ZMod.val hab
  · intro x hx
    exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), by
      simpa only [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hx).2⟩, ZMod.natCast_zmod_val x⟩

private theorem S_card :
    (Finset.univ.filter (fun x : ZMod N ↦ x^2+1=0)).card = gamma0EllipticTwoCount N := by
  rw [root_card, gamma0EllipticTwoCount]
  congr 1
  ext a
  simp only [Finset.mem_filter]
  rw [show (a : ZMod N)^2+1 = ((a^2+1 : ℕ) : ZMod N) by push_cast; rfl,
    ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private theorem ST_card :
    (Finset.univ.filter (fun x : ZMod N ↦ x^2+x+1=0)).card = gamma0EllipticThreeCount N := by
  rw [root_card, gamma0EllipticThreeCount]
  congr 1
  ext a
  simp only [Finset.mem_filter]
  rw [show (a : ZMod N)^2+a+1 = ((a^2+a+1 : ℕ) : ZMod N) by push_cast; rfl,
    ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private theorem S_table (a b t : ℕ) (ha : a < 2) (hb : b < 2) (ht : t < 4) (c : Bool)
    (hs : (-1 : ℂ)^a = (-1)^t * (-1)^b) (hc : c = true ↔ (-1 : ℂ)^b = Complex.I^t) :
    (a : ℚ)+b = 1-4*(if t=0 then (1/4 : ℚ) else if t=2 then -1/4 else 0)*(if c then 1 else -1) := by
  interval_cases t <;> interval_cases a <;> interval_cases b <;> cases c <;> norm_num at *

private theorem S_pair (K : CharacterKernel χ) (hp : χ (-1) = (-1 : ℂ)^k)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (x : ZMod N) (hx : x^2+1=0) :
    ((affineTaylorOrder A I x % 2 : ℕ) : ℚ) + (affineTaylorOrder A I (-x) % 2 : ℕ) =
      1 - 4 * gammaFour k * (if K.contains x then 1 else -1) := by
  let a := affineTaylorOrder A I x % 2
  let b := affineTaylorOrder A I (-x) % 2
  let t := k % 4
  have h := fricke_S_root_order A hA x hx
  have h' := fricke_S_root_order A hA (-x) (by simpa only [neg_sq] using hx)
  rw [← neg_one_mul x, map_mul, hp, neg_one_pow_eq_pow_mod_two, Complex.I_pow_eq_pow_mod] at h
  rw [neg_neg, neg_one_pow_eq_pow_mod_two, Complex.I_pow_eq_pow_mod] at h'
  have ha : (-1 : ℂ)^a = (-1)^t * (-1)^b := by
    rw [mul_assoc] at h
    change (-1 : ℂ)^a = (-1)^k * (χ x * Complex.I^t) at h
    change (-1 : ℂ)^b = χ x * Complex.I^t at h'
    rw [h', show (-1 : ℂ)^t = (-1)^k from (pow_eq_pow_mod k (by norm_num : (-1 : ℂ)^4=1)).symm]
    exact h
  have hunit : IsUnit x := isUnit_of_mul_isUnit_left (y := x) (by
    rw [← sq, eq_neg_of_add_eq_zero_left hx]
    exact isUnit_neg_one)
  have hc : K.contains x = true ↔ (-1 : ℂ)^b = Complex.I^t := by
    have hker : K.contains x = true ↔ χ x = 1 := by simpa using K.mem_iff hunit.unit
    rw [hker, h']
    exact ⟨fun he ↦ by rw [he, one_mul], fun he ↦ mul_right_cancel₀ (pow_ne_zero _ Complex.I_ne_zero)
      (he.trans (one_mul _).symm)⟩
  exact S_table a b t (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (K.contains x) ha hc

private theorem cube_primitive : IsPrimitiveRoot ((rho : ℂ)^2) 3 := by
  have h3 : (rho : ℂ)^3 = 1 := by linear_combination ((rho : ℂ)-1)*rho_sq
  apply isPrimitiveRoot_of_mem_nthRootsFinset Nat.prime_three
  · apply (Polynomial.mem_nthRootsFinset (by decide : 0<3) (1 : ℂ)).mpr
    rw [← pow_mul, Nat.mul_comm, pow_mul, h3, one_pow]
  · intro he
    have hr : (rho : ℂ) = -2 := by linear_combination rho_sq - he
    norm_num [hr] at he

set_option maxHeartbeats 1600000 in
private theorem ST_pair (K : CharacterKernel χ) (hp : χ (-1) = (-1 : ℂ)^k)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (x : ZMod N) (hx : x^2+x+1=0) :
    ((affineTaylorOrder A rho x % 3 : ℕ) : ℚ) + (affineTaylorOrder A rho (-1-x) % 3 : ℕ) =
      2 - 6 * gammaThree k * (if K.contains x then 1 else -(1/2)) := by
  let ζ := (rho : ℂ)^2
  let a := affineTaylorOrder A rho x % 3
  let b := affineTaylorOrder A rho (-1-x) % 3
  let t := k % 3
  have ha : a<3 := Nat.mod_lt _ (by decide)
  have hb : b<3 := Nat.mod_lt _ (by decide)
  have ht : t<3 := Nat.mod_lt _ (by decide)
  have hζ : IsPrimitiveRoot ζ 3 := cube_primitive
  have hz : ζ ≠ 0 := fun hz ↦ by simpa [hz] using hζ.pow_eq_one
  have ht0 : ζ^t ≠ 0 := pow_ne_zero _ hz
  have hpmod (i : ℕ) : ζ^i = ζ^(i%3) := pow_eq_pow_mod i hζ.pow_eq_one
  have hh := fricke_ST_root_order A hA hp x hx
  have hh' := fricke_ST_root_order A hA hp (-1-x) (by linear_combination hx)
  have hinv : -1-x = x^2 := by linear_combination -hx
  change ζ^_ = χ x * ζ^k at hh
  change ζ^_ = χ (-1-x) * ζ^k at hh'
  rw [hpmod (affineTaylorOrder A rho x), hpmod k] at hh
  rw [hpmod (affineTaylorOrder A rho (-1-x)), hpmod k, show χ (-1-x) = χ x^2 by rw [hinv, map_pow]] at hh'
  change ζ^a = χ x * ζ^t at hh
  change ζ^b = χ x^2 * ζ^t at hh'
  have hx3 : x^3=1 := by linear_combination (x-1)*hx
  have hχ3 : χ x^3=1 := by rw [← map_pow, hx3, map_one]
  have hu := isUnit_of_mul_isUnit_left (x := x) (y := x^2) (by rw [← pow_succ', hx3]; exact isUnit_one)
  have hker : K.contains x = true ↔ χ x = 1 := by simpa using K.mem_iff hu.unit
  change (a : ℚ)+b = 2 - 6*(if t=0 then (1/3 : ℚ) else if t=2 then -1/3 else 0)*
    (if K.contains x then 1 else -(1/2))
  by_cases hk : K.contains x = true
  · have hχ := hker.mp hk
    have e₁ := hζ.pow_inj ha ht (by simpa [hχ] using hh)
    have e₂ := hζ.pow_inj hb ht (by simpa [hχ] using hh')
    rw [e₁, e₂, ite_eq_left hk]
    interval_cases t <;> norm_num
  · have hχ := hker.not.mp hk
    have hχ₂ : χ x ^2 ≠ 1 := fun hh ↦ hχ (by simpa only [pow_succ, hh, one_mul] using hχ3)
    have hχ₀ : χ x ≠ 0 := fun hh ↦ by simp [hh] at hχ3
    have hneq (u v : ℕ) (y : ℂ) (h : ζ^u = y*ζ^v) (h₀ : ζ^v ≠ 0) (hy : y ≠ 1) : u ≠ v := by
      rintro rfl
      exact hy (mul_right_cancel₀ h₀ (h.symm.trans (one_mul _).symm))
    have hat := hneq a t _ hh ht0 hχ
    have hbt := hneq b t _ hh' ht0 hχ₂
    have hab : a ≠ b := by
      intro e
      rw [e, hh'] at hh
      have hc := mul_right_cancel₀ ht0 hh
      exact hχ (mul_left_cancel₀ hχ₀ (by simpa only [pow_two, mul_one] using hc : χ x * χ x = χ x * 1))
    rw [ite_eq_right hk]
    have hsum : a+b+t=3 := by omega
    interval_cases t <;> norm_num <;> exact_mod_cast (by omega : a+b = _)

private theorem pair_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (u : ι → ι)
    (hu : Function.Involutive u) (hs : ∀ i ∈ s, u i ∈ s)
    (f g : ι → ℚ) (a b : ℚ) (h : ∀ i ∈ s, f i+f (u i) = a-b*g i) :
    2 * ∑ i ∈ s, f i = s.card*a - b*∑ i ∈ s, g i := by
  have hperm : ∑ i ∈ s, f (u i) = ∑ i ∈ s, f i := by
    exact Finset.sum_bij' (fun i _ ↦ u i) (fun i _ ↦ u i) hs hs (fun i _ ↦ hu i) (fun i _ ↦ hu i) (fun _ _ ↦ rfl)
  have he := Finset.sum_congr rfl h
  simpa only [Finset.sum_add_distrib, hperm, ← two_mul, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.mul_sum] using he

/-- Sum of the normalized order-two remainders in the affine root chart. -/
theorem fricke_S_root_sum (K : CharacterKernel χ) (hp : χ (-1) = (-1 : ℂ)^k)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    (∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ x^2+1=0), ((affineTaylorOrder A I x % 2 : ℕ) : ℚ))/2 =
      (gamma0EllipticTwoCount N : ℚ)/4 - gammaFour k * ellipticTwo K.contains := by
  let s := Finset.univ.filter (fun x : ZMod N ↦ x^2+1=0)
  have h := pair_sum s Neg.neg neg_neg (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simpa only [neg_sq] using (Finset.mem_filter.mp hx).2⟩)
    (fun x ↦ ((affineTaylorOrder A I x % 2 : ℕ) : ℚ)) _ 1 (4*gammaFour k)
    (fun x hx ↦ S_pair K hp A hA x (Finset.mem_filter.mp hx).2)
  change 2 * _ = (s.card : ℚ)*1 - (4*gammaFour k)*ellipticTwo K.contains at h
  rw [show s.card = gamma0EllipticTwoCount N from S_card] at h
  dsimp only [s] at h
  linarith

/-- Sum of the normalized order-three remainders, pairing inverse cubic roots. -/
theorem fricke_ST_root_sum (K : CharacterKernel χ) (hp : χ (-1) = (-1 : ℂ)^k)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    (∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ x^2+x+1=0), ((affineTaylorOrder A rho x % 3 : ℕ) : ℚ))/3 =
      (gamma0EllipticThreeCount N : ℚ)/3 - gammaThree k * ellipticThree K.contains := by
  let s := Finset.univ.filter (fun x : ZMod N ↦ x^2+x+1=0)
  have h := pair_sum s (fun x ↦ -1-x) (fun x ↦ by ring) (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    linear_combination (Finset.mem_filter.mp hx).2⟩)
    (fun x ↦ ((affineTaylorOrder A rho x % 3 : ℕ) : ℚ)) _ 2 (6*gammaThree k)
    (fun x hx ↦ ST_pair K hp A hA x (Finset.mem_filter.mp hx).2)
  change 2 * _ = (s.card : ℚ)*2 - (6*gammaThree k)*ellipticThree K.contains at h
  rw [show s.card = gamma0EllipticThreeCount N from ST_card] at h
  dsimp only [s] at h
  linarith

end WeightTwoCusps.CharacterDimension

