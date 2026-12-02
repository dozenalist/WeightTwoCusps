module

public import Eisenstein.TorsionWeightOneRealization
public import Eisenstein.Tactic.ProductCoefficient

/-! # Finite Fourier coefficient formula for a GP product column -/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open UpperHalfPlane

variable {u v r s N : ℕ} [NeZero u] [NeZero v] [NeZero r] [NeZero s] [NeZero N]

/-- Arithmetic coefficient of a GP factor, including the conductor-one weight-two correction. -/
def productFactorCoefficient (k : ℕ+) (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u)
    (t : ℕ+) (n : ℕ) : ℂ :=
  if (k : ℕ) = 2 ∧ v = 1 ∧ u = 1 then
    if n = 0 then ((t : ℂ) - 1) / 24 else
      (ArithmeticFunction.sigma 1 n : ℂ) -
        if (t : ℕ) ∣ n then (t : ℂ) * (ArithmeticFunction.sigma 1 (n / t) : ℂ) else 0
  else fourierCoeff k β α t n

theorem qExpansion_productFactorCoefficient (k : ℕ+) (α : DirichletCharacter ℂ v)
    (β : DirichletCharacter ℂ u) (t : ℕ+) (h : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ)) (n : ℕ) :
    (qExpansion 1 (productFactor k α β t)).coeff n = productFactorCoefficient k α β t n := by
  unfold productFactorCoefficient
  by_cases hc : (k : ℕ) = 2 ∧ v = 1 ∧ u = 1
  · rw [ite_eq_left hc]
    obtain ⟨hk, rfl, rfl⟩ := hc
    have he : k = 2 := Subtype.ext hk
    subst k
    rw [coeff_corrected_factor]
    by_cases hn : n = 0 <;> simp only [hn, ite_true, ite_false] <;> ring
  · rw [ite_eq_right hc]
    exact qExpansion_productFactor_coeff k α β t hc h n

/-- Every coefficient of an admissible GP column reduces to the finite convolution of the
arithmetic coefficients of its two factors. For a split Hecke prime use the two Fourier
indices from the Hecke recurrence, including the contribution at degree zero. -/
theorem qExpansion_primitiveProductColumn_coeff (w n : ℕ) (k l t d p : ℕ+)
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u)
    (γ : DirichletCharacter ℂ s) (δ : DirichletCharacter ℂ r)
    (hw : (k : ℕ) + (l : ℕ) = w)
    (ht : (t : ℕ) * (u*v) ∣ N) (hd : (d : ℕ) * (r*s) ∣ N)
    (h₁ : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ)) (h₂ : δ (-1) * γ (-1) = (-1 : ℂ) ^ (l : ℕ))
    (hα : α.IsPrimitive) (hβ : β.IsPrimitive) (hγ : γ.IsPrimitive) (hδ : δ.IsPrimitive)
    (hp : p = 1 ∨ ((p : ℕ).Prime ∧ ((p : ℕ) : ZMod N) = 1)) :
    let a (m : ℕ) := ∑ i ∈ Finset.range (m+1),
      productFactorCoefficient k α β t i * productFactorCoefficient l γ δ d (m-i)
    (qExpansion 1 (productColumn w p (productFactor k α β t) (productFactor l γ δ d))).coeff n =
      if p = 1 then a n else a ((p : ℕ)*n) + if (p : ℕ) ∣ n then (p : ℂ) ^ (w-1) * a (n/p) else 0 := by
  intro a
  have conv (m : ℕ) : (qExpansion 1 (productFactor k α β t * productFactor l γ δ d)).coeff m = a m := by
    rw [← productColumn_one w, coeff_productColumn_factors]
    simp_rw [qExpansion_productFactorCoefficient k α β t h₁, qExpansion_productFactorCoefficient l γ δ d h₂]
    rfl
  rcases hp with rfl | ⟨hprime, hsplit⟩
  · simpa using conv n
  · have hp1 : p ≠ 1 := fun e ↦ hprime.ne_one (congrArg PNat.val e)
    have hw' : ((k : ℕ) : ℤ) + ((l : ℕ) : ℤ) = (w : ℤ) := by exact_mod_cast hw
    have hwpos : 0 < w := by have := k.pos; omega
    let F := realizedProductColumn hw' hwpos
      (productFactorRealization β α k t ht h₁ hβ hα)
      (productFactorRealization δ γ l d hd h₂ hδ hγ) 1 (Or.inl rfl)
    have hF := F.property.trans (productColumn_one ..)
    rw [ite_eq_right hp1, qExpansion_productColumn_split_coeff hwpos hprime hsplit F.val hF]
    simp_rw [conv]

end WeightTwoCusps.Eisenstein
