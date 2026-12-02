module

public import Eisenstein.CuspBasis.RationalPrefix

/-! # Rational coefficient certificates for real Dirichlet characters -/

@[expose] public section

namespace WeightTwoCusps.Eisenstein.Tactic

open DirichletCharacter UpperHalfPlane

/-- An empty exponent table gives the principal character. -/
def residueSign (N : ℕ) (xs : List ℕ) (n : ℕ) : ℤ :=
  if (n % N).Coprime N then (-1) ^ xs.getD (n % N) 0 else 0

theorem principal_sign (N n : ℕ) :
    (1 : DirichletCharacter ℂ N) (n : ZMod N) = (residueSign N [] n : ℂ) := by
  simp [principal_apply_nat, residueSign, Nat.Coprime, apply_ite]

theorem exponent_sign {N : ℕ} [NeZero N] (xs : List ℕ) (h₁ h₂) (n : ℕ) :
    CharacterKernel.characterOfExponents (exponentTableHom N 2 xs h₁ h₂) (n : ZMod N) =
      (residueSign N xs n : ℂ) := by
  rw [characterOfExponents_apply_table, stdAddChar_two]
  simp [residueSign, ZMod.val_natCast, apply_ite, Nat.Coprime]
  tauto

def bernoulliEval (k : ℕ) (x : ℚ) : ℚ :=
  let bs := bernoulliTable (k + 1)
  ∑ i ∈ Finset.range (k + 1), (-1 : ℚ) ^ i * bs[i]! * k.choose i * x ^ (k - i)

theorem bernoulliEval_eq (k : ℕ) (x : ℚ) :
    bernoulliEval k x = (Polynomial.bernoulli k).eval x := by
  simp only [bernoulliEval, Polynomial.bernoulli, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, bernoulli]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [bernoulliTable_correct _ _ (Finset.mem_range.mp hi)]

def signedBernoulli (N : ℕ) (xs : List ℕ) (k : ℕ) : ℚ :=
  (N : ℚ) ^ ((k : ℤ) - 1) * ∑ i ∈ Finset.range N,
    (residueSign N xs i : ℚ) * bernoulliEval k ((if i = 0 then N else i : ℕ) / (N : ℚ))

private theorem generalizedBernoulli_signed {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (xs : List ℕ) (hχ : ∀ n : ℕ, χ n = (residueSign N xs n : ℂ)) (k : ℕ) :
    χ.generalizedBernoulli k = (signedBernoulli N xs k : ℂ) := by
  rw [generalizedBernoulli_range, signedBernoulli]
  simp [bernoulliEval_eq, hχ, eq_ratCast]

/-- Accumulate the character-twisted divisor sum in the integers. -/
def signedSum (u v : ℕ) (α β : List ℕ) (e n : ℕ) : ℕ → ℤ
  | 0 => 0
  | d + 1 => signedSum u v α β e n d +
    if d + 1 ∣ n then residueSign u β (n / (d + 1)) * residueSign v α (d + 1) * (d + 1 : ℕ) ^ e
    else 0

private theorem signedSum_range (u v : ℕ) (α β : List ℕ) (e n c : ℕ) :
    signedSum u v α β e n c = ∑ d ∈ Finset.range c, if d + 1 ∣ n then
      residueSign u β (n / (d + 1)) * residueSign v α (d + 1) * (d + 1 : ℕ) ^ e else 0 := by
  induction c with
  | zero => simp [signedSum]
  | succ c ih => rw [signedSum, ih, Finset.sum_range_succ]

private theorem twisted_signed {u v : ℕ} [NeZero u] [NeZero v]
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u) (xs ys : List ℕ)
    (hα : ∀ n : ℕ, α n = (residueSign v xs n : ℂ))
    (hβ : ∀ n : ℕ, β n = (residueSign u ys n : ℂ)) (e n : ℕ) :
    twistedDivisorSum e β α n = (signedSum u v xs ys e n n : ℂ) := by
  rw [twistedDivisorSum_apply, Nat.divisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range,
    signedSum_range]
  have ha (i : ℕ) : α ((i : ZMod v) + 1) = (residueSign v xs (i + 1) : ℂ) := by
    simpa using hα (i + 1)
  simp [Nat.add_comm, ha, hβ, apply_ite]

def signedTable (u v : ℕ) (xs ys : List ℕ) (k t p : ℕ) : List ℚ :=
  let c := (if u = 1 then -signedBernoulli v xs k / (2 * k) else 0) +
    (if k = 1 ∧ v = 1 then -signedBernoulli u ys 1 / 2 else 0)
  (List.range p).map fun n ↦ if n = 0 then c else if t ∣ n then
    (signedSum u v xs ys (k - 1) (n / t) (n / t) : ℚ) else 0

theorem first_coeffs_signed {u v : ℕ} [NeZero u] [NeZero v]
    (k t : ℕ+) (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u)
    (xs ys : List ℕ) (hα : ∀ n : ℕ, α n = (residueSign v xs n : ℂ))
    (hβ : ∀ n : ℕ, β n = (residueSign u ys n : ℂ))
    (hn : ¬ ((k : ℕ) = 2 ∧ v = 1 ∧ u = 1))
    (hp : residueSign u ys (-1 : ZMod u).val * residueSign v xs (-1 : ZMod v).val =
      (-1 : ℤ) ^ (k : ℕ)) (p : ℕ) :
    first_coeffs p (productFactor k α β t) = (signedTable u v xs ys k t p).map Rat.cast := by
  have hpar : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ) := by
    simpa [← hα, ← hβ] using congrArg (Int.cast : ℤ → ℂ) hp
  rw [first_coeffs_eq_map_range, signedTable, List.map_map]
  apply List.map_congr_left
  intro n _
  rw [qExpansion_productFactor_coeff _ _ _ _ hn hpar]
  simp only [fourierCoeff, constantTerm, Function.comp_apply, generalizedBernoulli_signed α xs hα,
    generalizedBernoulli_signed β ys hβ, twisted_signed α β xs ys hα hβ]
  split_ifs <;> push_cast <;> ring

end WeightTwoCusps.Eisenstein.Tactic
