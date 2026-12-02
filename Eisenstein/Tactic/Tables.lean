module

public import WeightTwoCusps.QExpansion
public import TauCeti.NumberTheory.ArithmeticFunction.TwistedDivisorSum
public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli

/-! # Certificates for Eisenstein coefficient evaluation -/

@[expose] public section

namespace WeightTwoCusps.Eisenstein

open DirichletCharacter UpperHalfPlane

/-- Use a previously proved prefix as a coefficient lookup table. -/
theorem coeff_of_prefix {f : ℍ → ℂ} {m : ℕ} {xs : List ℂ}
    (h : first_coeffs m f = xs) (n : ℕ) (hn : n < m) :
    (qExpansion 1 f).coeff n = xs[n]'(by simpa [← h] using hn) := by
  subst xs
  exact (first_coeffs_getElem m f n (by simpa using hn)).symm

/-- A finite table of character values, indexed by the least nonnegative residue.
A proof of each entry allows the evaluator to reuse the table at any integer index. -/
structure CharacterTable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) where
  values : Fin N → ℂ
  correct (i : Fin N) : χ (i.val : ZMod N) = values i

theorem CharacterTable.apply_nat {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (tab : CharacterTable χ) (n : ℕ) :
    χ (n : ZMod N) = tab.values ⟨n % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
  simpa using tab.correct ⟨n % N, Nat.mod_lt _ (NeZero.pos N)⟩

namespace Tactic

/-- A certified longer prefix supplies every shorter prefix of the same form. -/
theorem prefix_of_prefix {f : ℍ → ℂ} {m : ℕ} {xs : List ℂ}
    (h : first_coeffs m f = xs) (n : ℕ) (hn : n ≤ m) :
    first_coeffs n f = xs.take n := by
  subst xs
  simp only [first_coeffs_eq_map_range, ← List.map_take, List.take_range, Nat.min_eq_left hn]

/-- To extend a certificate, only indices starting at the end of the stored prefix are needed. -/
theorem extend_prefix {f : ℍ → ℂ} {m n : ℕ} {xs ys : List ℂ}
    (h : first_coeffs m f = xs) (hm : m ≤ n) (hfront : ys.take m = xs)
    (htail : (List.range (n - m)).map (fun j ↦ (qExpansion 1 f).coeff (m + j)) = ys.drop m) :
    first_coeffs n f = ys := by
  calc
    first_coeffs n f = first_coeffs m f ++ (List.range (n - m)).map
        (fun j ↦ (qExpansion 1 f).coeff (m + j)) := by
      simp only [first_coeffs_eq_map_range]
      conv_lhs => rw [← Nat.add_sub_of_le hm, List.range_add, List.map_append, List.map_map]
      rfl
    _ = ys := by rw [h, ← hfront, htail, List.take_append_drop]

/-- The polynomial at a single prime power. Only two character values are needed. -/
def primePowerFactor (a b : ℂ) (r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (r + 1), a ^ (r - j) * b ^ j

theorem primePowerFactor_one (a b : ℂ) : primePowerFactor a b 1 = a + b := by
  simp [primePowerFactor, Finset.sum_range_succ]

/-- Multiply the local polynomial for `p^r` by an already certified coprime factor. -/
theorem factor_step {u v e n p r m : ℕ} {ψ : DirichletCharacter ℂ u}
    {φ : DirichletCharacter ℂ v} {z : ℂ} (hn : n = p ^ r * m) (hp : p.Prime)
    (hc : p.Coprime m) (hm : twistedDivisorSum e ψ φ m = z) :
    twistedDivisorSum e ψ φ n =
      primePowerFactor (ψ p) (φ p * (p : ℂ) ^ e) r * z := by
  rw [hn, (isMultiplicative_twistedDivisorSum e ψ φ).map_mul_of_coprime (hc.pow_left r),
    hm, twistedDivisorSum_apply_prime_pow _ _ _ _ hp, primePowerFactor]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, ← pow_mul, Nat.mul_comm e j, mul_assoc]

theorem cast_sigma (e n : ℕ) :
    (ArithmeticFunction.sigma e n : ℂ) =
      twistedDivisorSum e (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n := by
  simp

theorem principal_apply_nat (N n : ℕ) :
    (1 : DirichletCharacter ℂ N) (n : ZMod N) = if n.Coprime N then 1 else 0 := by
  split_ifs with h
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)
  · exact MulChar.map_nonunit _ (fun hu ↦ h ((ZMod.isUnit_iff_coprime n N).mp hu))

theorem principal_apply_residue {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (a : ZMod N) (hχ : χ = 1) : χ a = if a.val.Coprime N then 1 else 0 := by
  subst χ
  simpa only [ZMod.natCast_zmod_val] using principal_apply_nat N a.val

theorem modOne_apply (χ : DirichletCharacter ℂ 1) (a : ZMod 1) : χ a = 1 := by
  rw [Subsingleton.elim a 1, map_one]

/-- Enumerate a residue sum by natural numbers for certified finite evaluation. -/
theorem sum_residues {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ a, f a = ∑ i ∈ Finset.range N, f i := by
  cases N with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ N =>
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    change f i = f (i.val : ZMod (N + 1))
    rw [ZMod.natCast_zmod_val]

/-- A formula for finite evaluation. Each argument of the Bernoulli polynomial
is a rational number formed directly from the residue index. -/
theorem generalizedBernoulli_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ) :
    χ.generalizedBernoulli k = algebraMap ℚ ℂ ((N : ℚ) ^ ((k : ℤ) - 1)) *
      ∑ i ∈ Finset.range N, χ (i : ZMod N) * algebraMap ℚ ℂ
        ((Polynomial.bernoulli k).eval (((if i = 0 then N else i : ℕ) : ℚ) / N)) := by
  rw [generalizedBernoulli_def, sum_residues]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hv := ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  have hz : (i : ZMod N) = 0 ↔ i = 0 := by
    constructor
    · intro h
      exact hv.symm.trans ((congrArg ZMod.val h).trans ZMod.val_zero)
    · rintro rfl
      exact Nat.cast_zero
  simp only [hv, hz]

/-- The positive-convention Bernoulli numbers through degree `n-1`, computed
once per degree by the same recurrence as Mathlib's `bernoulli'`. -/
def bernoulliTable : ℕ → Array ℚ
  | 0 => #[]
  | n + 1 =>
    let b := bernoulliTable n
    b.push (1 - ∑ j ∈ Finset.range n, (n.choose j : ℚ) / (n - j + 1) * b[j]!)

@[simp] theorem bernoulliTable_size (n : ℕ) : (bernoulliTable n).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bernoulliTable, ih]

theorem bernoulliTable_correct (n i : ℕ) (hi : i < n) :
    (bernoulliTable n)[i]! = bernoulli' i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [bernoulliTable, getElem!_pos _ _ (by simpa using hi), Array.getElem_push]
    split_ifs with h
    · rw [← getElem!_pos (bernoulliTable n) i h]
      exact ih i (by simpa using h)
    · have : i = n := by simp at h; omega
      subst i
      rw [bernoulli'_def]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]

theorem bernoulli'_lookup (n : ℕ) : bernoulli' n = (bernoulliTable (n + 1))[n]! :=
  (bernoulliTable_correct _ _ (Nat.lt_succ_self n)).symm

end Tactic
end WeightTwoCusps.Eisenstein
