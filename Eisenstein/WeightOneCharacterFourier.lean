module

public import Eisenstein.TorsionCharacter
public import Eisenstein.WeightOneHecke

/-! # Finite Fourier sums for character-weighted torsion points in weight one

At level `u * v` the Fourier transform in the second torsion coordinate is
supported on multiples of `u`. On this support it is a primitive Gauss sum
at level `v`. The first coordinate selects multiples of `v`.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open Complex DirichletCharacter ZMod TauCeti.EisensteinSeries
open scoped Real

variable {u v : ℕ} [NeZero u] [NeZero v]
variable (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

private theorem sum_residues_eq_range (m : ℕ) [NeZero m] (f : ℕ → ℂ) :
    ∑ a : ZMod m, f a.val = ∑ i ∈ Finset.range m, f i := by
  cases m with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ m => exact Fin.sum_univ_eq_sum_range f (m + 1)

private theorem sum_residue_blocks (f : ℕ → ℂ) (v u : ℕ) :
    ∑ b ∈ Finset.range (v * u), f b =
      ∑ j ∈ Finset.range u, ∑ r ∈ Finset.range v, f (v * j + r) := by
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem stdAddChar_scaled (s m : ℕ) [NeZero s] [NeZero m] {N : ℕ} [NeZero N]
    (hN : N = s * m) (x : ℤ) :
    stdAddChar ((s * x : ℤ) : ZMod N) = stdAddChar (x : ZMod m) := by
  subst N
  rw [stdAddChar_coe, stdAddChar_coe]
  congr 1
  push_cast
  field_simp [NeZero.ne s, NeZero.ne m]

private theorem charWeight_int_pair (a b : ℤ) :
    charWeight (u*v) ψ φ ![(a : ZMod (u*v)), (b : ZMod (u*v))] =
      if (v : ℤ) ∣ a then ψ ((a / v : ℤ) : ZMod u) * φ⁻¹ (b : ZMod v) else 0 := by
  have he : ((↑) : ℤ → ZMod (u*v)) ∘ ![a,b] = ![(a : ZMod (u*v)), (b : ZMod (u*v))] := by
    ext i
    fin_cases i <;> rfl
  have H := charWeight_intCast ψ φ (N := u*v) dvd_rfl ![a,b]
  rw [he] at H
  rw [H]
  by_cases h : (v : ℤ) ∣ a <;> simp [h]

/-- The finite transform of the inverse character pulled back from level `v`.
The congruence restriction and the Gauss sum include negative Fourier indices. -/
theorem weightOneCharDFT (hφ : φ.IsPrimitive) (d : ℤ) :
    ∑ b : ZMod (u*v), φ⁻¹ (b.val : ZMod v) * stdAddChar (b * (d : ZMod (u*v))) =
      if (u : ℤ) ∣ d then (u : ℂ) * (φ ((d / u : ℤ) : ZMod v) * gaussSum φ⁻¹ stdAddChar)
      else 0 := by
  let F (b : ℕ) := φ⁻¹ (b : ZMod v) * stdAddChar ((b * d : ℤ) : ZMod (u*v))
  have hF (b : ZMod (u*v)) :
      φ⁻¹ (b.val : ZMod v) * stdAddChar (b * (d : ZMod (u*v))) = F b.val := by
    simp [F]
  have hb (j r : ℕ) : F (v*j+r) =
      stdAddChar ((j*d : ℤ) : ZMod u) * F r := by
    have hs : stdAddChar ((v*(j*d) : ℤ) : ZMod (u*v)) = stdAddChar ((j*d : ℤ) : ZMod u) := by
      exact stdAddChar_scaled v u (Nat.mul_comm u v) (j*d)
    simp only [F, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [show ((v : ℤ)*j+r)*d = v*(j*d)+r*d by ring, Int.cast_add, AddChar.map_add_eq_mul, hs]
    ring
  have hshift : ∑ j ∈ Finset.range u, stdAddChar ((j*d : ℤ) : ZMod u) =
      if (u : ℤ) ∣ d then (u : ℂ) else 0 := by
    rw [← sum_residues_eq_range u]
    simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.card,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ite, Nat.cast_zero] using
      (AddChar.sum_mulShift (d : ZMod u) (ZMod.isPrimitive_stdAddChar u))
  simp_rw [hF]
  rw [sum_residues_eq_range, Nat.mul_comm u v, sum_residue_blocks]
  simp_rw [hb, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hshift]
  split_ifs with hd
  · congr 1
    obtain ⟨m,rfl⟩ := hd
    have hi : (φ⁻¹).IsPrimitive := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
    rw [Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (NeZero.ne u))]
    rw [← sum_residues_eq_range v]
    have ht (a : ZMod v) : F a.val = φ⁻¹ a * stdAddChar ((m : ZMod v) * a) := by
      simp only [F, ZMod.natCast_zmod_val]
      rw [show (a.val : ℤ) * (u*m) = u*(m*a.val) by ring, stdAddChar_scaled u v rfl]
      simp
    simpa only [ht, gaussSum, AddChar.mulShift_apply, inv_inv] using
      (gaussSum_mulShift_of_isPrimitive stdAddChar hi (m : ZMod v))
  · exact zero_mul _

private theorem selectedCharacter_sum (hφ : φ.IsPrimitive) (c d : ℤ) :
    ∑ a : Fin 2 → ZMod (u*v), charWeight (u*v) ψ φ a *
        (if (c : ZMod (u*v)) = a 0 then stdAddChar (a 1 * (d : ZMod (u*v))) else 0) =
      if (v : ℤ) ∣ c then ψ ((c / v : ℤ) : ZMod u) *
        (if (u : ℤ) ∣ d then (u : ℂ) * (φ ((d / u : ℤ) : ZMod v) * gaussSum φ⁻¹ stdAddChar)
         else 0) else 0 := by
  rw [← (finTwoArrowEquiv (ZMod (u*v))).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_eq_single (c : ZMod (u*v))]
  · simp only [ite_true]
    have hw (b : ZMod (u*v)) := charWeight_int_pair ψ φ c b.val
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hw
    simp_rw [hw]
    by_cases hc : (v : ℤ) ∣ c
    · simp only [hc, ite_true, mul_assoc, ← Finset.mul_sum, weightOneCharDFT (u := u) φ hφ]
    · simp [hc]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Dividing both coordinates of a supported divisor pair identifies the
finite divisor sum with the ordinary twisted divisor sum. -/
private theorem weighted_divisors (l : ℕ) (hl : l ≠ 0) :
    ∑ d ∈ (u*v*l).divisors,
        (if v ∣ u*v*l/d ∧ u ∣ d then ψ ((u*v*l/d/v : ℕ) : ZMod u) * φ ((d/u : ℕ) : ZMod v)
         else 0) = twistedDivisorSum 0 ψ φ l := by
  let e : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
    ⟨fun x ↦ (v*x.1, u*x.2), fun x y h ↦ Prod.ext
      (Nat.eq_of_mul_eq_mul_left (NeZero.pos v) (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left (NeZero.pos u) (congrArg Prod.snd h))⟩
  have hs : ((u*v*l).divisorsAntidiagonal.filter (fun a ↦ v ∣ a.1 ∧ u ∣ a.2)) =
      l.divisorsAntidiagonal.map e := by
    ext ⟨a,b⟩
    simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_map,
      mul_ne_zero (mul_ne_zero (NeZero.ne u) (NeZero.ne v)) hl, hl, ne_eq,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨hab, ⟨j,rfl⟩, ⟨k,rfl⟩⟩
      refine ⟨(j,k), ?_, rfl⟩
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (NeZero.pos u) (NeZero.pos v))
      calc u * v * (j * k) = v * j * (u * k) := by ring
           _ = u * v * l := hab
    · rintro ⟨⟨j,k⟩, hjk, h⟩
      change (v*j,u*k) = (a,b) at h
      cases h
      refine ⟨?_, dvd_mul_right .., dvd_mul_right ..⟩
      calc v * j * (u * k) = u * v * (j*k) := by ring
           _ = u * v * l := by rw [hjk]
  rw [← Nat.sum_divisorsAntidiagonal' (f := fun c d ↦ if v ∣ c ∧ u ∣ d then
    ψ ((c/v : ℕ) : ZMod u) * φ ((d/u : ℕ) : ZMod v) else 0)]
  rw [← Finset.sum_filter, hs, Finset.sum_map, twistedDivisorSum_apply,
    ← Nat.sum_divisorsAntidiagonal' (f := fun c d ↦ ψ (c : ZMod u) * φ (d : ZMod v) * (d : ℂ)^0)]
  apply Finset.sum_congr rfl
  rintro ⟨x,y⟩ _
  change ψ (((v*x)/v : ℕ) : ZMod u) * φ (((u*y)/u : ℕ) : ZMod v) = _
  simp [NeZero.pos u, NeZero.pos v]

private theorem signedCharacter_sum (hφ : φ.IsPrimitive) (hpar : ψ (-1) * φ (-1) = -1)
    (c d : ℕ) :
    ∑ a : Fin 2 → ZMod (u*v), charWeight (u*v) ψ φ a *
        ((if (c : ZMod (u*v)) = a 0 then stdAddChar (a 1 * (d : ZMod (u*v))) else 0) -
         (if (c : ZMod (u*v)) = -a 0 then stdAddChar (-(a 1 * (d : ZMod (u*v)))) else 0)) =
      (2 * u * gaussSum φ⁻¹ stdAddChar) * (if v ∣ c ∧ u ∣ d then
        ψ ((c/v : ℕ) : ZMod u) * φ ((d/u : ℕ) : ZMod v) else 0) := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  have hp := selectedCharacter_sum ψ φ hφ (c : ℤ) (d : ℤ)
  have hm := selectedCharacter_sum ψ φ hφ (-(c : ℤ)) (-(d : ℤ))
  simp only [Int.cast_neg, Int.cast_natCast, neg_eq_iff_eq_neg, mul_neg] at hp hm
  rw [hp, hm]
  simp only [dvd_neg, Int.natCast_dvd_natCast]
  by_cases hvc : v ∣ c <;> by_cases hud : u ∣ d <;> simp [hvc,hud]
  obtain ⟨j,rfl⟩ := hvc
  obtain ⟨k,rfl⟩ := hud
  simp only [Nat.cast_mul, ← mul_neg, Int.mul_ediv_cancel_left _
    (Int.natCast_ne_zero.mpr (NeZero.ne u)), Int.mul_ediv_cancel_left _
    (Int.natCast_ne_zero.mpr (NeZero.ne v)), Nat.mul_div_cancel_left _ (NeZero.pos u),
    Nat.mul_div_cancel_left _ (NeZero.pos v), Int.cast_neg, Int.cast_natCast]
  rw [show -(j : ZMod u) = (-1) * j by ring, show -(k : ZMod v) = (-1) * k by ring,
    map_mul, map_mul]
  linear_combination -(ψ j * (u : ℂ) * φ k * gaussSum φ⁻¹ stdAddChar) * hpar

/-- Normalizing factor for the character-weighted weight-one torsion form. -/
def torsionWeightOneScale : ℂ := (-4 * π * Complex.I / v) * gaussSum φ⁻¹ stdAddChar

theorem torsionWeightOneScale_ne_zero (hφ : φ.IsPrimitive) : torsionWeightOneScale φ ≠ 0 := by
  have hi : (φ⁻¹).IsPrimitive := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  have hg : gaussSum φ⁻¹ stdAddChar ≠ 0 := by
    intro h
    have H := gaussSum_mul_gaussSum_inv_eq_card_of_isPrimitive hi (isPrimitive_stdAddChar v)
    rw [h, zero_mul, ZMod.card] at H
    exact Nat.cast_ne_zero.mpr (NeZero.ne v) H.symm
  simp [torsionWeightOneScale, hg, Real.pi_ne_zero, NeZero.ne v]

/-- At a positive Fourier degree in the local parameter of width one,
the finite transform of the point coefficients is the twisted divisor sum. -/
theorem weightOneWeighted_positive (hφ : φ.IsPrimitive) (hpar : ψ (-1) * φ (-1) = -1)
    (l : ℕ) (hl : l ≠ 0) (C : (Fin 2 → ZMod (u*v)) → ℂ)
    (hC : ∀ a, C a = (-2 * π * Complex.I / (u*v : ℕ)) *
        ∑ d ∈ (u*v*l).divisors,
          ((if ((u*v*l/d : ℕ) : ZMod (u*v)) = a 0 then stdAddChar (a 1 * (d : ZMod (u*v)))
            else 0) -
           (if ((u*v*l/d : ℕ) : ZMod (u*v)) = -a 0 then stdAddChar (-(a 1 * (d : ZMod (u*v))))
            else 0))) :
    ∑ a, charWeight (u*v) ψ φ a * C a =
      torsionWeightOneScale φ * twistedDivisorSum 0 ψ φ l := by
  simp_rw [hC, mul_left_comm (charWeight (u*v) ψ φ _) (-2 * π * Complex.I / _),
    Finset.mul_sum _ _ (charWeight (u*v) ψ φ _)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [signedCharacter_sum ψ φ hφ hpar, ← Finset.mul_sum, weighted_divisors ψ φ l hl]
  unfold torsionWeightOneScale
  push_cast
  field_simp [NeZero.ne u, NeZero.ne v]
  ring

/-- The other width-`u*v` degrees vanish already in the finite Fourier sum. -/
theorem weightOneWeighted_nonmultiple (hφ : φ.IsPrimitive) (hpar : ψ (-1) * φ (-1) = -1)
    (n : ℕ) (hn : ¬u*v ∣ n) (C : (Fin 2 → ZMod (u*v)) → ℂ)
    (hC : ∀ a, C a = (-2 * π * Complex.I / (u*v : ℕ)) *
      ∑ d ∈ n.divisors,
        ((if ((n/d : ℕ) : ZMod (u*v)) = a 0 then stdAddChar (a 1 * (d : ZMod (u*v))) else 0) -
         (if ((n/d : ℕ) : ZMod (u*v)) = -a 0 then stdAddChar (-(a 1 * (d : ZMod (u*v))))
          else 0))) :
    ∑ a, charWeight (u*v) ψ φ a * C a = 0 := by
  simp_rw [hC, mul_left_comm (charWeight (u*v) ψ φ _) (-2 * π * Complex.I / _),
    Finset.mul_sum _ _ (charWeight (u*v) ψ φ _)]
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro d hd
  rw [signedCharacter_sum ψ φ hφ hpar]
  have h : ¬(v ∣ n / d ∧ u ∣ d) := by
    rintro ⟨hv,hu⟩
    exact hn ((Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)) ▸ Nat.mul_dvd_mul hu hv)
  simp [h]

private theorem sum_weightOneBernoulli (hψ : ψ ≠ 1) :
    ∑ a : ZMod u, ψ a * ((a.val : ℂ) / u - 1 / 2) = ψ.generalizedBernoulli 1 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, MulChar.sum_eq_zero_of_ne_one hψ,
    zero_mul, sub_zero, generalizedBernoulli_one_of_ne_one hψ]
  simp only [map_div₀, map_natCast]

private theorem charWeight_factor (a b : ZMod (u*v)) :
    charWeight (u*v) ψ φ ![a,b] =
      (if v ∣ a.val then ψ ((a.val / v : ℕ) : ZMod u) else 0) * φ⁻¹ (b.val : ZMod v) := by
  have H := charWeight_int_pair ψ φ a.val b.val
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.natCast_dvd_natCast,
    ← Int.natCast_div, ite_mul, zero_mul] using H

/-- The cotangent term of a point with first coordinate zero is killed by the
nonprincipal complementary-divisor character. The remaining finite sum gives
the Bernoulli constant even when the other character has conductor one. -/
theorem weightOneWeighted_constant (hψ : ψ ≠ 1) (hφ : φ.IsPrimitive)
    (C : (Fin 2 → ZMod (u*v)) → ℂ) (hC : ∀ a, a 0 ≠ 0 → C a =
      (2 * π * Complex.I / (u*v : ℕ)) * ((a 0).val / ((u*v : ℕ) : ℂ) - 1/2)) :
    ∑ a, charWeight (u*v) ψ φ a * C a = torsionWeightOneScale φ * constantTerm 1 ψ φ := by
  have hu : u ≠ 1 := fun h ↦ hψ (ψ.level_one' h)
  let A (a : ZMod (u*v)) := if v ∣ a.val then ψ ((a.val/v : ℕ) : ZMod u) else 0
  let B (a : ZMod (u*v)) := (2 * π * Complex.I / (u*v : ℕ)) *
    ((a.val : ℂ) / (u*v : ℕ) - 1/2)
  have ht (a b : ZMod (u*v)) : charWeight (u*v) ψ φ ![a,b] * C ![a,b] =
      (A a * B a) * φ⁻¹ (b.val : ZMod v) := by
    rw [charWeight_factor]
    by_cases ha : a = 0
    · subst a
      simp [A, ψ.map_zero' hu]
    · rw [hC _ (by simpa using ha)]
      change (A a * _) * B a = _
      ring
  rw [← (finTwoArrowEquiv (ZMod (u*v))).symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, ht, ← Finset.mul_sum, ← Finset.sum_mul]
  have hb := weightOneCharDFT (u := u) φ hφ 0
  simp only [Int.cast_zero, mul_zero, AddChar.map_zero_eq_one, mul_one, dvd_zero, ite_true,
    Int.zero_ediv] at hb
  rw [hb]
  by_cases hv : v = 1
  · subst v
    rw [show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, one_mul]
    have hA (a : ZMod (u*1)) : A a = ψ (a.val : ZMod u) := by simp [A]
    have hs : ∑ a : ZMod (u*1), A a * B a =
        (2 * π * Complex.I / u) * ψ.generalizedBernoulli 1 := by
      simp only [hA, B]
      rw [sum_residues_eq_range (u*1) (fun i ↦ ψ (i : ZMod u) *
        (2 * π * Complex.I / (u*1 : ℕ) * ((i : ℂ) / (u*1 : ℕ) - 1/2))), Nat.mul_one,
        ← sum_residues_eq_range u]
      simp only [ZMod.natCast_zmod_val]
      simp_rw [mul_left_comm (ψ _) (2 * π * Complex.I / u), ← Finset.mul_sum]
      rw [sum_weightOneBernoulli ψ hψ]
    rw [hs]
    simp only [torsionWeightOneScale, constantTerm, hu, ite_false,
      show ((1 : ℕ+) : ℕ) = 1 from rfl, and_self, ite_true,
      Nat.cast_one, div_one, zero_add]
    field_simp [NeZero.ne u]
    ring
  · simp [φ.map_zero' hv, constantTerm, hu, hv]

end WeightTwoCusps.Eisenstein
