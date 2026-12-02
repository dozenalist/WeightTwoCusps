/-
Adapted from anthropics/fermats-last-theorem at 6e837e75355538c7f80bab5b956861e86c4eacc2,
P2M/Sol/S_AlgebraicCurve_exists_divisor_forall_eq_weightFloor.lean and
P2M/Sol/S_AlgebraicCurve_six_mul_degree_eq_mul_finrank_of_forall_eq_weightFloor_of_ord_eq_three_two.lean.
Copyright (c) 2026 Anthropic, PBC. Released under the Apache 2.0 license.
See Dimension/FLT/LICENSE and Dimension/FLT/NOTICE.
-/
module

public import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_TranscendenceTower_degree_poleDivisor_eq_finrank
public import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_TranscendenceTower_poleDivisor_apply
import Mathlib.Tactic

/-! # The weight divisor used in the independent-family lower bound

For weight `2m` the local multiplicities away from infinity are
`⌊2m ord(j)/3⌋` above zero and `⌊m ord(j−1728)/2⌋` above 1728.
At poles of `j` one uses `m ord(j)`. For a cover with full elliptic
ramification this divisor has degree `m [F : K(j)]/6`.
-/

@[expose] public noncomputable section

open AlgebraicCurve

namespace WeightTwoCusps.CharacterDimension

variable {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
  [Algebra E F] [IsScalarTower K E F] [Algebra.IsSeparable E F] [HasPrincipalDivisors K F]

/-- The principal divisor determined by the normalized orders of a nonzero function. -/
def ordDivisor (y : F) (hy : y ≠ 0) : Divisor K F :=
  (HasPrincipalDivisors.exists_divisor (K := K) y hy).choose

theorem ordDivisor_apply (y : F) (hy : y ≠ 0) (v : Place K F) :
    ordDivisor y hy v = v.ord y :=
  (HasPrincipalDivisors.exists_divisor (K := K) y hy).choose_spec.1 v

theorem ordDivisor_degree (y : F) (hy : y ≠ 0) : (ordDivisor (K := K) y hy).degree = 0 :=
  (HasPrincipalDivisors.exists_divisor (K := K) y hy).choose_spec.2

/-- The algebraic weight divisor defined using the two elliptic values of the j-map. -/
def weightFloorDivisor (y : F) (hy : y ≠ 0) (hc : y - 1728 ≠ 0) (m : ℕ) : Divisor K F :=
  Finsupp.mapRange (fun a : ℤ ↦ if 0 < a then (2 * m * a) / 3 else m * a)
      (by simp) (ordDivisor y hy) +
    Finsupp.mapRange (fun b : ℤ ↦ if 0 < b then (m * b) / 2 else 0)
      (by simp) (ordDivisor (y - 1728) hc)

theorem weightFloorDivisor_apply (y : F) (hy : y ≠ 0) (hc : y - 1728 ≠ 0)
    (m : ℕ) (v : Place K F) :
    weightFloorDivisor y hy hc m v =
      (if 0 < v.ord y then (2 * (m : ℤ) * v.ord y) / 3 else (m : ℤ) * v.ord y) +
      (if 0 < v.ord (y - 1728) then ((m : ℤ) * v.ord (y - 1728)) / 2 else 0) := by
  simp only [weightFloorDivisor, Finsupp.add_apply, Finsupp.mapRange_apply, ordDivisor_apply]

theorem ord_sub_const_of_neg (v : Place K F) {y : F} (hy : y ≠ 0)
    (c : K) (h : v.ord y < 0) : v.ord (y - algebraMap K F c) = v.ord y := by
  have hlog : 0 < WithZero.log (v.adicValuation y) := neg_neg_iff_pos.mp h
  have hv : 1 < v.adicValuation y := (WithZero.log_lt_log one_ne_zero
    (v.adicValuation_ne_zero hy)).mp (by simpa only [WithZero.log_one] using hlog)
  rw [Place.ord, Place.ord, Valuation.map_sub_eq_of_lt_left _
    ((v.adicValuation_algebraMap_le_one c).trans_lt hv)]

private theorem poles_shift (v : Place K F) {y : F} (hy : y ≠ 0) (hc : y - 1728 ≠ 0) :
    min (v.ord (y - 1728)) 0 = min (v.ord y) 0 := by
  by_cases h : v.ord y < 0
  · simpa only [map_ofNat] using congrArg (fun x : ℤ ↦ min x 0)
      (ord_sub_const_of_neg v hy (1728 : K) h)
  · by_cases h' : v.ord (y - 1728) < 0
    · have he := ord_sub_const_of_neg v hc (-(1728 : K)) h'
      simp only [map_neg, map_ofNat, sub_neg_eq_add, sub_add_cancel] at he
      omega
    · omega

/-- For a transcendence tower the pullback of infinity has local order
`max(0, -ord(j))`. -/
theorem towerPoleDivisor_eq_max_neg_ord (T : TranscendenceTower K E F) (v : Place K F) :
    T.poleDivisor v = max 0 (-v.ord T.xF) := by
  classical
  rw [T.poleDivisor_apply, Place.ord_restrict, Finsupp.single_apply]
  by_cases h : v.restrict E = T.v
  · simp [h, T.hxv]
  · simp [Ne.symm h, mul_nonneg (Int.natCast_nonneg _) (T.hxreg _ h)]

/-- Full elliptic ramification gives the exact degree of the even-weight divisor.
The right hand side is the field degree of the given cover times half the weight. -/
theorem six_mul_degree_weightFloorDivisor [FiniteDimensional E F] (T : TranscendenceTower K E F)
    (m : ℕ) (hy : T.xF ≠ 0) (hc : T.xF - 1728 ≠ 0)
    (h0 : ∀ v : Place K F, 0 < v.ord T.xF → v.ord T.xF = 3)
    (h1728 : ∀ v : Place K F, 0 < v.ord (T.xF - 1728) → v.ord (T.xF - 1728) = 2) :
    6 * (weightFloorDivisor (K := K) T.xF hy hc m).degree = (m : ℤ) * Module.finrank E F := by
  classical
  let A : Divisor K F := ordDivisor T.xF hy
  let B : Divisor K F := ordDivisor (T.xF - 1728) hc
  have hd : (6 : ℤ) • weightFloorDivisor T.xF hy hc m =
      (4 * (m : ℤ)) • A + (3 * (m : ℤ)) • B + (m : ℤ) • T.poleDivisor := by
    ext v
    simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul, A, B,
      ordDivisor_apply, weightFloorDivisor_apply, towerPoleDivisor_eq_max_neg_ord]
    have hp := poles_shift v hy hc
    by_cases ha : 0 < v.ord T.xF <;> by_cases hb : 0 < v.ord (T.xF - 1728)
    · rw [ite_eq_left ha, ite_eq_left hb, h0 _ ha, h1728 _ hb]
      simp
      ring
    · have hz : v.ord (T.xF - 1728) = 0 := by omega
      rw [ite_eq_left ha, ite_eq_right hb, h0 _ ha, hz]
      simp
      ring
    · have hz : v.ord T.xF = 0 := by omega
      rw [ite_eq_right ha, ite_eq_left hb, h1728 _ hb, hz]
      simp
      ring
    · have he : v.ord (T.xF - 1728) = v.ord T.xF := by omega
      rw [ite_eq_right ha, ite_eq_right hb, he, max_eq_right (by omega : 0 ≤ -v.ord T.xF)]
      ring
  have h := congrArg Divisor.degree hd
  simpa only [map_add, map_zsmul, smul_eq_mul, A, B, ordDivisor_degree, mul_zero, zero_add,
    T.degree_poleDivisor_eq_finrank] using h

end WeightTwoCusps.CharacterDimension
