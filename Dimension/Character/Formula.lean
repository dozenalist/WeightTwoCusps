module

public import Dimension.Character.Arithmetic
import Mathlib.Tactic

/-!
# Correctness of the finite arithmetic

The executable expression agrees exactly in ℂ with the classical character
sums and the conductor-restricted divisor sum of Quer, Theorem 2.3.
-/

@[expose] public section
namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem trivialOnReductionKernel_iff (K : CharacterKernel χ) {d : ℕ} (hd : d ∣ N) :
    trivialOnReductionKernel K.contains d = true ↔ χ.conductor ∣ d := by
  rw [← DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hd,
    DirichletCharacter.mem_conductorSet_iff, DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  simp only [trivialOnReductionKernel, decide_eq_true_eq, K.mem_iff]
  have hmod (u : (ZMod N)ˣ) : (u : ZMod N).val % d = 1 % d ↔ ZMod.unitsMap hd u = 1 := by
    rw [Units.ext_iff, ZMod.unitsMap_val, Units.val_one]
    rw [ZMod.cast_eq_val]
    simpa only [Nat.ModEq, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (u : ZMod N).val 1 d).symm
  simp only [hmod]
  change (∀ u : (ZMod N)ˣ, _ → _) ↔ ∀ ⦃u : (ZMod N)ˣ⦄, _ → _
  constructor
  · intro h u hu
    exact Units.ext (by simpa only [MulChar.coe_toUnitHom, Units.val_one] using h u hu)
  · intro h u hu
    exact congrArg Units.val (h (u := u) hu)

theorem cuspTerm_eq (K : CharacterKernel χ) :
    cuspTerm K.contains =
      ∑ d ∈ N.divisors, if d.gcd (N / d) ∣ N / χ.conductor then
        (d.gcd (N / d)).totient else 0 := by
  apply Finset.sum_congr rfl
  intro d hd
  have hg := (Nat.gcd_dvd_left d (N / d)).trans (Nat.dvd_of_mem_divisors hd)
  simp only [trivialOnReductionKernel_iff K (Nat.div_dvd_of_dvd hg),
    Nat.dvd_div_iff_mul_dvd hg, Nat.dvd_div_iff_mul_dvd χ.conductor_dvd_level, Nat.mul_comm]

omit [NeZero N] in
theorem parityTest_iff (K : CharacterKernel χ) (k : ℕ) :
    K.contains (-1) = decide (Even k) ↔ χ (-1) = (-1 : ℂ) ^ k := by
  have hm := K.mem_iff (-1 : (ZMod N)ˣ)
  change K.contains (-1) = true ↔ χ (-1) = 1 at hm
  have hs : χ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  by_cases hk : Even k
  · simpa only [decide_eq_true hk, hk.neg_one_pow] using hm
  · rw [decide_eq_false hk, (Nat.not_even_iff_odd.mp hk).neg_one_pow]
    rw [Bool.eq_false_iff]
    change (¬ K.contains (-1) = true) ↔ _
    exact hm.not.trans (by rcases sq_eq_one_iff.mp hs with h | h <;> norm_num [h])

omit [NeZero N] in
private theorem kernel_iff_of_unit (K : CharacterKernel χ) {x : ZMod N} (hx : IsUnit x) :
    K.contains x = true ↔ χ x = 1 := by simpa using K.mem_iff hx.unit

theorem ellipticTwo_eq (K : CharacterKernel χ) (he : χ (-1) = 1) :
    (ellipticTwo K.contains : ℂ) =
      ∑ a ∈ Finset.univ.filter (fun a : ZMod N ↦ a ^ 2 + 1 = 0), χ a := by
  unfold ellipticTwo
  push_cast
  apply Finset.sum_congr rfl
  intro a ha
  have ha' : a ^ 2 = -1 := eq_neg_of_add_eq_zero_left (Finset.mem_filter.mp ha).2
  have hu : IsUnit a := isUnit_of_mul_isUnit_left (y := a) (by rw [← sq, ha']; exact isUnit_neg_one)
  have hs : χ a ^ 2 = 1 := by rw [← map_pow, ha', he]
  rcases sq_eq_one_iff.mp hs with h | h <;> norm_num [kernel_iff_of_unit K hu, h]

omit [NeZero N] in
private theorem cube_of_root {a : ZMod N} (h : a ^ 2 + a + 1 = 0) :
    a ^ 3 = 1 := by linear_combination (a - 1) * h

theorem ellipticThree_eq (K : CharacterKernel χ) :
    (ellipticThree K.contains : ℂ) =
      ∑ a ∈ Finset.univ.filter (fun a : ZMod N ↦ a ^ 2 + a + 1 = 0), χ a := by
  let roots := Finset.univ.filter (fun a : ZMod N ↦ a ^ 2 + a + 1 = 0)
  have hperm : (∑ a ∈ roots, χ (-1 - a)) = ∑ a ∈ roots, χ a := by
    refine Finset.sum_bij' (fun a _ ↦ -1 - a) (fun a _ ↦ -1 - a) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linear_combination (Finset.mem_filter.mp ha).2
    · intro a ha
      apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linear_combination (Finset.mem_filter.mp ha).2
    · intros; ring
    · intros; ring
    · intros; rfl
  have hpair : (2 : ℂ) * (ellipticThree K.contains : ℂ) =
      (∑ a ∈ roots, χ a) + ∑ a ∈ roots, χ (-1 - a) := by
    unfold ellipticThree
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    have h3 := cube_of_root h
    have hu : IsUnit a := isUnit_of_mul_isUnit_left (y := a ^ 2) (by
      rw [← pow_succ', h3]; exact isUnit_one)
    have heq : -1 - a = a ^ 2 := by linear_combination -h
    rw [heq, map_pow]
    have hz : χ a ^ 3 = 1 := by rw [← map_pow, h3, map_one]
    by_cases hχ : χ a = 1
    · norm_num [kernel_iff_of_unit K hu, hχ]
    · have hf : (χ a - 1) * (χ a ^ 2 + χ a + 1) = 0 := by linear_combination hz
      have := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hχ)
      simp [kernel_iff_of_unit K hu, hχ]
      linear_combination -this
  rw [hperm] at hpair
  linear_combination hpair / 2

/-- The classical complex RHS in the compatible-parity case. -/
noncomputable def cohenOesterle (k : ℕ) (χ : DirichletCharacter ℂ N) : ℂ := by
  classical
  exact (if k = 2 ∧ χ = 1 then 1 else 0) +
    ((k : ℂ) - 1) * (indexTerm N : ℂ) / 12 +
    (gammaFour k : ℂ) * (∑ a ∈ Finset.univ.filter (fun a : ZMod N ↦ a ^ 2 + 1 = 0), χ a) +
    (gammaThree k : ℂ) * (∑ a ∈ Finset.univ.filter (fun a : ZMod N ↦ a ^ 2 + a + 1 = 0), χ a) -
    ((∑ d ∈ N.divisors, if d.gcd (N / d) ∣ N / χ.conductor then
      (d.gcd (N / d)).totient else 0 : ℕ) : ℂ) / 2

theorem formula_eq_cohenOesterle (K : CharacterKernel χ) {k : ℕ}
    (h : χ (-1) = (-1 : ℂ) ^ k) :
    (formula k K.contains : ℂ) = cohenOesterle k χ := by
  classical
  rw [formula, ite_eq_left ((parityTest_iff K k).mpr h), cohenOesterle]
  have hone : trivialOnReductionKernel K.contains 1 = true ↔ χ = 1 := by
    rw [trivialOnReductionKernel_iff K (one_dvd _), Nat.dvd_one,
      DirichletCharacter.eq_one_iff_conductor_eq_one]
  have hfour : (gammaFour k : ℂ) * (ellipticTwo K.contains : ℂ) =
      (gammaFour k : ℂ) * ∑ a ∈ Finset.univ.filter (fun a : ZMod N ↦ a ^ 2 + 1 = 0), χ a := by
    by_cases he : Even k
    · rw [ellipticTwo_eq K (h.trans he.neg_one_pow)]
    · have h2 := Nat.even_iff.mpr.mt he
      have h0 : k % 4 ≠ 0 := by omega
      have h2' : k % 4 ≠ 2 := by omega
      simp [gammaFour, h0, h2']
  push_cast
  simp only [hone, hfour, ellipticThree_eq K, cuspTerm_eq K]
  split_ifs <;> push_cast <;> rfl

end WeightTwoCusps.CharacterDimension
