module

public import Eisenstein.FactorConstants
public import Eisenstein.TorsionConstants
public import Eisenstein.TorsionWeightOneRealization

/-! # Finite cusp values for every GP product factor

For a dilation by `t`, supply the integral cusp matrix `γ` and any reduced
matrix `δ` for the column `(t * γ 0 0, γ 1 0)`. The two first-column equations
are integer checks. The value then uses finite sums of character values,
roots of unity and Bernoulli polynomials.
-/

@[expose] public noncomputable section

open UpperHalfPlane ModularForm Matrix Matrix.SpecialLinearGroup ZMod
open TauCeti.EisensteinSeries
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein

variable {u v N : ℕ} [NeZero u] [NeZero v] [NeZero N]
variable (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- Undilated weight-one constant, oriented with the nonprincipal character first. -/
def weightOneFactorCuspValue (δ : SL(2, ℤ)) : ℂ :=
  (-(v : ℂ) / (4 * (u*v : ℕ) * gaussSum φ⁻¹ stdAddChar)) *
    ∑ a : Fin 2 → ZMod (u*v), charWeight (u*v) ψ φ
      (a ᵥ* ((δ⁻¹ : SL(2, ℤ)) : SL(2, ZMod (u*v)))) * weightOnePointBoundary (a 0) (a 1)

/-- Undilated ordinary weight-two constant. -/
def weightTwoFactorCuspValue (δ : SL(2, ℤ)) : ℂ :=
  (-((v : ℂ)^2) / (4 * gaussSum φ⁻¹ stdAddChar)) *
    ∑ a : Fin 2 → ZMod (u*v), charWeight (u*v) ψ φ
      (a ᵥ* ((δ⁻¹ : SL(2, ℤ)) : SL(2, ZMod (u*v)))) * torsionPointBernoulli a

/-- The normalized DFT and Bernoulli formula in weights at least three. -/
def highFactorCuspValue (k t : ℕ+) (γ : SL(2, ℤ)) : ℂ :=
  let g := Int.gcd (γ 1 0) t
  let c := γ 1 0 / g
  let a := (t : ℤ) * γ 0 0 / g
  if (v : ℤ) ∣ c then
    ((g : ℂ) / (t : ℕ)) ^ (k : ℕ) * (ψ ((-(c / v) : ℤ) : ZMod u) * φ⁻¹ (a : ZMod v)) *
      (-((v : ℂ) ^ (k : ℕ)) / (2 * (-1 : ℂ)^(k : ℕ) * (k : ℕ) * gaussSum φ⁻¹ stdAddChar)) *
      (((u * v : ℕ) : ℂ)⁻¹ * ∑ b : ZMod (u * v), dft (constantRowWeight ψ φ) b *
        (((Polynomial.bernoulli (k : ℕ)).eval (residueFraction b) : ℚ) : ℂ)) else 0

open Classical in
/-- Finite GP-normalized value at a cusp, incorporating dilation and the weight-two correction. -/
def productFactorCuspValue (k t : ℕ+) (γ δ : SL(2, ℤ)) : ℂ :=
  let g := Int.gcd (γ 1 0) t
  if k = 1 then
    (g : ℂ) / (t : ℕ) * (if ψ = 1 then weightOneFactorCuspValue φ ψ δ
      else weightOneFactorCuspValue ψ φ δ)
  else if k = 2 then
    if u = 1 ∧ v = 1 then (-1 / 24 : ℂ) * (1 - (g : ℂ)^2 / (t : ℕ))
    else ((g : ℂ) / (t : ℕ))^2 * weightTwoFactorCuspValue ψ φ δ
  else highFactorCuspValue ψ φ k t γ

private theorem constantTermAt_one_of_coe (t : ℕ+) (hN : (t : ℕ) * (u*v) ∣ N)
    (hp : ψ (-1) * φ (-1) = -1) (hψ : ψ ≠ 1) (hφ : φ.IsPrimitive)
    (f : ModularForm (CongruenceSubgroup.Gamma1 N) 1) (hf : (f : ℍ → ℂ) = productFactor 1 φ ψ t)
    (γ δ : SL(2, ℤ)) (ha : (t : ℤ) * γ 0 0 = δ 0 0 * Int.gcd (γ 1 0) t)
    (hc : γ 1 0 = δ 1 0 * Int.gcd (γ 1 0) t) :
    constantTermAt γ f = (Int.gcd (γ 1 0) t : ℂ) / (t : ℕ) * weightOneFactorCuspValue ψ φ δ := by
  let F := weightOneFromTorsion ψ φ (weightOneTorsionFamily (u*v))
  have he : f = (dilatedCharacterForm t hN F).val := DFunLike.ext' (hf.trans
    (dilatedCharacterForm_coe_productFactor 1 φ ψ (by norm_num) (by simpa using hp) F
      (weightOneFromTorsion_eq_productFactor ψ φ hψ hφ hp) t hN).symm)
  rw [he, constantTermAt_dilatedCharacterForm t hN F γ δ ha hc, zpow_one]
  exact congrArg (_ * ·) (constantTermAt_normalizedTorsionWeightOne ψ φ δ)

/-- The public factor realization has the finite cusp value at every integral matrix.
The same value is obtained with every choice of reduced second column. -/
theorem constantTermAt_productFactorRealization (k t : ℕ+) (hN : (t : ℕ) * (u*v) ∣ N)
    (hp : ψ (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ)) (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive)
    (γ δ : SL(2, ℤ)) (ha : (t : ℤ) * γ 0 0 = δ 0 0 * Int.gcd (γ 1 0) t)
    (hc : γ 1 0 = δ 1 0 * Int.gcd (γ 1 0) t) :
    constantTermAt γ (productFactorRealization ψ φ k t hN hp hψ hφ).val.val =
      productFactorCuspValue ψ φ k t γ δ := by
  classical
  by_cases hk1 : k = 1
  · subst k
    let R := productFactorRealization ψ φ 1 t hN hp hψ hφ
    have hpar : ψ (-1) * φ (-1) = -1 := by simpa using hp
    change constantTermAt γ (R.val.val : ModularForm (CongruenceSubgroup.Gamma1 N) 1) = _
    by_cases h : ψ = 1
    · have hφ' : φ ≠ 1 := by
        intro e
        rw [h, e, MulChar.one_apply isUnit_one.neg, MulChar.one_apply isUnit_one.neg] at hpar
        norm_num at hpar
      have hd : (t : ℕ) * (v*u) ∣ N := by rwa [Nat.mul_comm v u]
      refine (constantTermAt_one_of_coe φ ψ t hd (by rwa [mul_comm]) hφ' hψ R.val.val
        (R.property.trans (productFactor_one_swap ψ φ t).symm) γ δ ha hc).trans ?_
      simp only [productFactorCuspValue, ite_eq_left h, ↓reduceIte]
    · refine (constantTermAt_one_of_coe ψ φ t hN hpar h hφ R.val.val R.property γ δ ha hc).trans ?_
      simp only [productFactorCuspValue, ite_eq_right h, ↓reduceIte]
  by_cases hk2 : k = 2
  · subst k
    let R := productFactorRealization ψ φ 2 t hN hp hψ hφ
    by_cases h : u = 1 ∧ v = 1
    · obtain ⟨rfl, rfl⟩ := h
      have ht : (t : ℕ) ∣ N := by simpa using hN
      let g := correctedE2AtGamma1 N (t : ℕ) ht
      have he : R.val.val = (-1 / 24 : ℂ) • g := DFunLike.ext' (R.property.trans (by
        simp only [productFactor, show ((2 : ℕ+) : ℕ) = 2 from rfl, and_self, ite_true]
        rfl))
      have htγ : constantTermAt γ g = constantTermAt γ (correctedE2 (t : ℕ)) := by
        simp only [constantTermAt_eq_valueAtInfty, coe_translate, g, coe_correctedE2AtGamma1]
      change constantTermAt γ R.val.val = _
      rw [he]
      change constantTermAt γ ((-1 / 24 : ℂ) • g) = _
      rw [_root_.map_smul, smul_eq_mul, htγ, constantTermAt_correctedE2]
      simp [productFactorCuspValue, hk1]
    · have hne : ψ ≠ 1 ∨ φ ≠ 1 := by
        by_cases h' : ψ = 1
        · exact Or.inr fun e ↦ h ⟨level_eq_one_of_principal_primitive h' hψ,
            level_eq_one_of_principal_primitive e hφ⟩
        · exact Or.inl h'
      let F := normalizedTorsionWeightTwo ψ φ (dvd_refl (u*v))
      have he : R.val.val = (dilatedCharacterForm t hN F).val := DFunLike.ext'
        (R.property.trans (dilated_normalizedTorsionWeightTwo_eq_productFactor ψ φ
          (dvd_refl (u*v)) t hN hne (by simpa using hp) hφ).symm)
      change constantTermAt γ R.val.val = _
      rw [he]
      refine (constantTermAt_dilatedCharacterForm t hN F γ δ ha hc).trans ?_
      simpa only [F, zpow_ofNat, productFactorCuspValue, ite_eq_right hk1, ↓reduceIte, ite_eq_right h,
        weightTwoFactorCuspValue] using congrArg (((Int.gcd (γ 1 0) t : ℂ) / (t : ℕ))^2 * ·)
          (constantTermAt_normalizedTorsionWeightTwo ψ φ (dvd_refl (u*v)) δ)
  have hk : 3 ≤ ((k : ℕ) : ℤ) := by
    have h1 : (k : ℕ) ≠ 1 := fun h ↦ hk1 (Subtype.ext h)
    have h2 : (k : ℕ) ≠ 2 := fun h ↦ hk2 (Subtype.ext h)
    have h := k.pos
    omega
  let R := productFactorRealization ψ φ k t hN hp hψ hφ
  have he : R.val.val = normalizedCharEisensteinSeriesMFRaise ψ φ (t : ℕ) hk hN :=
    DFunLike.ext' (R.property.trans (productFactor_eq_raised k φ ψ t hk hN hp hφ))
  change constantTermAt γ R.val.val = _
  rw [he]
  simpa only [productFactorCuspValue, ite_eq_right hk1, ite_eq_right hk2, highFactorCuspValue] using
    constantTermAt_raised_finite k t ψ φ hk hN γ

private theorem constantTermAt_mul_of_coe {k l w : ℤ} (hw : k + l = w)
    (f : ModularForm (CongruenceSubgroup.Gamma1 N) k)
    (g : ModularForm (CongruenceSubgroup.Gamma1 N) l)
    (F : ModularForm (CongruenceSubgroup.Gamma1 N) w) (hF : ⇑F = ⇑f * ⇑g) (γ : SL(2, ℤ)) :
    constantTermAt γ F = constantTermAt γ f * constantTermAt γ g := by
  subst w
  have he : F = f.mul g := DFunLike.ext' (hF.trans (ModularForm.coe_mul f g).symm)
  rw [he, constantTermAt_mul]

section Product

variable {u' v' w : ℕ} [NeZero u'] [NeZero v']
variable (ψ' : DirichletCharacter ℂ u') (φ' : DirichletCharacter ℂ v')
variable (k l t s : ℕ+) (hw : (k : ℕ) + ((l : ℕ) : ℤ) = (w : ℤ))
variable (ht : (t : ℕ) * (u*v) ∣ N) (hs : (s : ℕ) * (u'*v') ∣ N)
variable (hk : ψ (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ))
variable (hl : ψ' (-1) * φ' (-1) = (-1 : ℂ) ^ (l : ℕ))
variable (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) (hψ' : ψ'.IsPrimitive) (hφ' : φ'.IsPrimitive)
variable (γ δ ε : SL(2, ℤ))
variable (hta : (t : ℤ) * γ 0 0 = δ 0 0 * Int.gcd (γ 1 0) t)
variable (htc : γ 1 0 = δ 1 0 * Int.gcd (γ 1 0) t)
variable (hsa : (s : ℤ) * γ 0 0 = ε 0 0 * Int.gcd (γ 1 0) s)
variable (hsc : γ 1 0 = ε 1 0 * Int.gcd (γ 1 0) s)

include hw ht hs hk hl hψ hφ hψ' hφ' hta htc hsa hsc

/-- An ordinary GP column's boundary is the product of its two finite factor values.
Equality of functions allows the supplied form to carry any proven target character. -/
theorem constantTermAt_productColumn_one_of_coe (F : ModularForm (CongruenceSubgroup.Gamma1 N) w)
    (hF : ⇑F = productColumn w 1 (productFactor k φ ψ t) (productFactor l φ' ψ' s)) :
    constantTermAt γ F =
      productFactorCuspValue ψ φ k t γ δ * productFactorCuspValue ψ' φ' l s γ ε := by
  let L := productFactorRealization ψ φ k t ht hk hψ hφ
  let R := productFactorRealization ψ' φ' l s hs hl hψ' hφ'
  have h : ⇑F = ⇑L.val.val * ⇑R.val.val := by
    rw [L.property, R.property]
    exact hF.trans (productColumn_one ..)
  exact (constantTermAt_mul_of_coe hw L.val.val R.val.val F h γ).trans (congrArg₂ (· * ·)
    (constantTermAt_productFactorRealization ψ φ k t ht hk hψ hφ γ δ hta htc)
    (constantTermAt_productFactorRealization ψ' φ' l s hs hl hψ' hφ' γ ε hsa hsc))

/-- A single rewrite computes a boundary entry for an unshifted pair of public GP factors. -/
theorem constantTermAt_realizedProductColumn_one (hwpos : 0 < w) :
    constantTermAt γ (realizedProductColumn hw hwpos
      (productFactorRealization ψ φ k t ht hk hψ hφ)
      (productFactorRealization ψ' φ' l s hs hl hψ' hφ') 1 (Or.inl rfl)).val.val =
      productFactorCuspValue ψ φ k t γ δ * productFactorCuspValue ψ' φ' l s γ ε :=
  constantTermAt_productColumn_one_of_coe ψ φ ψ' φ' k l t s hw ht hs hk hl hψ hφ hψ' hφ'
    γ δ ε hta htc hsa hsc _ (realizedProductColumn hw hwpos
      (productFactorRealization ψ φ k t ht hk hψ hφ)
      (productFactorRealization ψ' φ' l s hs hl hψ' hφ') 1 (Or.inl rfl)).property

end Product

end WeightTwoCusps.Eisenstein
