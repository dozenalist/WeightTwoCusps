module

public import Eisenstein.ProductBasisForm
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
public import TauCeti.NumberTheory.ArithmeticFunction.PrimeRecurrence

/-! A weight-one form spanning its character space, with nonzero constant term and
first coefficient one, has Eisenstein coefficients. The constant term of each
prime Hecke transform determines its eigenvalue, including at primes dividing the level. -/

@[expose] public noncomputable section

open UpperHalfPlane DirichletCharacter HeckeRing.GL2

namespace WeightTwoCusps.Eisenstein

private theorem weightOneDivisorSum_prime_mul {N p : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hp : p.Prime) (m : ℕ) :
    let a := twistedDivisorSum 0 (1 : DirichletCharacter ℂ 1) χ
    a (p * m) = (1 + χ p) * a m - if p ∣ m then χ p * a (m / p) else 0 := by
  let a := twistedDivisorSum 0 (1 : DirichletCharacter ℂ 1) χ
  have hone : (1 : DirichletCharacter ℂ 1) (p : ZMod 1) = 1 := by
    rw [Subsingleton.elim (p : ZMod 1) 1, map_one]
  have hprime : a p = 1 + χ p := by simp [a, twistedDivisorSum_apply_prime _ _ _ hp, hone]
  by_cases hm : m = 0
  · simp [hm]
  rw [← hprime]
  apply TauCeti.prime_mul_eq_of_prime_pow_recurrence_of_coprime_mul_eq
    (L := 1) hp (Nat.coprime_one_right _) _ _ m hm (Nat.coprime_one_right _)
  · intro u v huv _ _
    exact (isMultiplicative_twistedDivisorSum ..).map_mul_of_coprime huv
  · intro r
    rw [hprime]
    simp only [twistedDivisorSum_apply_prime_pow _ _ _ _ hp, hone, one_pow, one_mul,
      Nat.mul_zero, pow_zero, mul_one]
    rw [Finset.sum_range_succ (n := r + 2), Finset.sum_range_succ (n := r + 1), pow_succ]
    ring

/-- All positive coefficients, from the constant term of the prime Hecke operators. -/
theorem weightOne_coeff_of_spans {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (f : modFormCharSpace 1 χ.toUnitHom)
    (hspan : ∀ g : modFormCharSpace 1 χ.toUnitHom, ∃ c : ℂ, g = c • f)
    (h₀ : (qExpansion 1 f.val).coeff 0 ≠ 0) (h₁ : (qExpansion 1 f.val).coeff 1 = 1)
    {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 f.val).coeff n = twistedDivisorSum 0 (1 : DirichletCharacter ℂ 1) χ n := by
  let a (m : ℕ) := (qExpansion 1 f.val).coeff m
  let b := twistedDivisorSum 0 (1 : DirichletCharacter ℂ 1) χ
  apply sub_eq_zero.mp
  apply TauCeti.eq_zero_of_forall_prime_mul_eq_of_one_eq_zero_of_ne_zero_of_coprime
    (a := fun m ↦ a m - b m) (L := 1) _ (by simp [a, b, h₁]) n hn (Nat.coprime_one_right _)
  intro p hp _
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, hc⟩ := hspan ⟨heckeTNat 1 p f.val, heckeTNat_mem_modFormCharSpace 1 _ hp f.property⟩
  have hrec := (heckeTNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom
    hp f.property c).mp (congrArg Subtype.val hc)
  have he (m : ℕ) : a (p * m) = c * a m - if p ∣ m then χ p * a (m / p) else 0 := by
    simpa [a, MulChar.ofUnitHom_eq] using hrec m
  have hzero := he 0
  simp only [Nat.mul_zero, dvd_zero, ↓reduceIte, Nat.zero_div] at hzero
  have hc' : c = 1 + χ p := by
    apply mul_right_cancel₀ h₀
    change c * a 0 = (1 + χ p) * a 0
    linear_combination -hzero
  refine ⟨1 + χ p, χ p, ?_⟩
  intro m _
  rw [he, hc', show b (p * m) = _ from weightOneDivisorSum_prime_mul χ hp m]
  split_ifs <;> ring

/-- In weight one either GP divisor character can be placed first. This holds
after dilation, including the constant coefficient. -/
theorem productFactor_one_swap {u v : ℕ} [NeZero u] [NeZero v]
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u) (t : ℕ+) :
    productFactor 1 α β t = productFactor 1 β α t := by
  by_cases h : β (-1) * α (-1) = (-1 : ℂ) ^ ((1 : ℕ+) : ℕ)
  · have h' : α (-1) * β (-1) = (-1 : ℂ) ^ ((1 : ℕ+) : ℕ) := by rwa [mul_comm]
    simp only [productFactor, show ((1 : ℕ+) : ℕ) ≠ 2 by decide, false_and, ite_false,
      dite_eq_left h, dite_eq_left h']
    funext z
    unfold series
    exact tsum_congr fun n ↦ congrArg (fun x : ℂ ↦ x * _) (fourierCoeff_one_swap β α t n)
  · have h' : α (-1) * β (-1) ≠ (-1 : ℂ) ^ ((1 : ℕ+) : ℕ) := by rwa [mul_comm]
    simp only [productFactor, show ((1 : ℕ+) : ℕ) ≠ 2 by decide, false_and, ite_false,
      dite_eq_right h, dite_eq_right h']

end WeightTwoCusps.Eisenstein
