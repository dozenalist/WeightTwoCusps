module

public import Dimension.Character.FrickePlacesRemainder
public import Dimension.Character.EllipticCycles
import Mathlib.Tactic

/-! # Leading Taylor coefficients on the affine elliptic cosets -/

@[expose] public noncomputable section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups ModularForm Manifold
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound
  (rho rho_sq ST_smul_rho S_smul_I)

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {k : ℕ}

private theorem denom_SL_mul (a b : SL(2, ℤ)) (p : ℍ) :
    denom (mapGL ℝ (a*b)) p = denom (mapGL ℝ a) (b • p : ℍ) * denom (mapGL ℝ b) p := by
  rw [map_mul, denom_cocycle_σ]
  simp
  rfl

private theorem denom_conjugate_at_fixed (g u : SL(2, ℤ)) (p : ℍ) (hp : u • p = p) :
    denom (mapGL ℝ (g⁻¹*u*g)) (g⁻¹ • p : ℍ) = denom (mapGL ℝ u) p := by
  apply mul_right_cancel₀ (denom_ne_zero (mapGL ℝ g⁻¹) p)
  rw [← denom_SL_mul, show (g⁻¹*u*g)*g⁻¹ = g⁻¹*u by group, denom_SL_mul, hp, mul_comm]

/-- The exponent of the first nonzero Taylor coefficient at the lift
represented by the affine elliptic coset x. -/
def affineTaylorOrder (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (p : ℍ) (x : ZMod N) : ℕ :=
  analyticOrderNatAt (⇑A.val ∘ ofComplex) (((gamma0AffineRep N x)⁻¹ • p : ℍ) : ℂ)

omit [NeZero N] in
theorem affineTaylorOrder_eq (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (p : ℍ) (x : ZMod N) :
    (affineTaylorOrder A p x : ℤ) = TauCeti.orderOfVanishingAt A.val ((gamma0AffineRep N x)⁻¹ • p) := by
  let z := ((gamma0AffineRep N x)⁻¹ • p : ℍ)
  have ha := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (f := (⇑A.val : ℍ → ℂ)) A.val.holo' z.im_pos
  rw [TauCeti.orderOfVanishingAt_def, affineTaylorOrder, analyticOrderNatAt, ha.meromorphicOrderAt_eq]
  cases h : analyticOrderAt (⇑A.val ∘ ofComplex) (z : ℂ) using ENat.recTopCoe <;> simp [z] at h ⊢

private theorem affine_leading_coefficient (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (u : SL(2, ℤ)) (p : ℍ) (hu : u • p = p) (x : ZMod N)
    (hfixed : u • (gamma0AffineRep N x : SL(2, ℤ) ⧸ Gamma0 N) = gamma0AffineRep N x)
    (hentry : (((gamma0AffineRep N x)⁻¹ * u * gamma0AffineRep N x) 1 1 : ZMod N) = -x) :
    (1 / (denom (mapGL ℝ u) p)^2) ^ affineTaylorOrder A p x =
      χ (-x) * denom (mapGL ℝ u) p ^ k := by
  let g := gamma0AffineRep N x
  have hmem : g⁻¹ * u * g ∈ Gamma0 N := by
    have hh := hfixed.symm
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, ← mul_assoc] at hh
    exact hh
  let d : Gamma0 N := ⟨g⁻¹*u*g,hmem⟩
  have hp : (d : SL(2, ℤ)) • (g⁻¹ • p) = g⁻¹ • p := by
    change (g⁻¹*u*g) • (g⁻¹ • p) = _
    simp [mul_smul, hu]
  have h := elliptic_mod_character_order A (fun h ↦ hA (Subtype.ext (DFunLike.coe_injective h))) d (g⁻¹ • p) hp
  change (1 / denom (mapGL ℝ (g⁻¹*u*g)) (g⁻¹ • p : ℍ)^2)^affineTaylorOrder A p x =
    χ (((g⁻¹*u*g) 1 1 : ℤ) : ZMod N) * denom (mapGL ℝ (g⁻¹*u*g)) (g⁻¹ • p : ℍ) ^ (k : ℤ) at h
  rw [denom_conjugate_at_fixed g u p hu] at h
  change (1 / denom (mapGL ℝ u) p ^ 2) ^ affineTaylorOrder A p x =
    χ (((g⁻¹*u*g) 1 1 : ℤ) : ZMod N) * denom (mapGL ℝ u) p ^ (k : ℤ) at h
  simpa only [hentry, zpow_natCast, g] using h

/-- At an S-fixed coset, the weight and the character give the parity of the Taylor order. -/
theorem fricke_S_root_order (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (x : ZMod N) (hx : x^2 + 1 = 0) :
    (-1 : ℂ) ^ affineTaylorOrder A I x = χ (-x) * Complex.I ^ k := by
  have h := affine_leading_coefficient A hA S I S_smul_I x
    ((gamma0_S_fixed_affine_iff N _).mpr ⟨x,hx,rfl⟩) (by
      simp [gamma0AffineRep, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, coe_S, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two])
  have hd : denom (mapGL ℝ S) I = Complex.I := by simp [denom, coe_S]
  rw [hd, Complex.I_sq] at h
  simpa using h

/-- With compatible parity, the ST multiplier is the cube root ρ²; the
central sign cancels against the value of χ at −1. -/
theorem fricke_ST_root_order (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (hp : χ (-1) = (-1 : ℂ)^k) (x : ZMod N) (hx : x^2 + x + 1 = 0) :
    ((rho : ℂ)^2) ^ affineTaylorOrder A rho x = χ x * ((rho : ℂ)^2)^k := by
  have h := affine_leading_coefficient A hA (S*T) rho ST_smul_rho x
    ((gamma0_ST_fixed_affine_iff N _).mpr ⟨x,hx,rfl⟩) (by
      simp [gamma0AffineRep, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, coe_S, coe_T, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two])
  have hd : denom (mapGL ℝ (S*T)) rho = (rho : ℂ)+1 := by
    simp [denom, coe_S, coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : (rho : ℂ)+1 ≠ 0 := by
    intro hz
    have hr : (rho : ℂ) = -1 := by linear_combination hz
    have ht := rho_sq
    norm_num [hr] at ht
  have hinv : 1 / ((rho : ℂ)+1)^2 = (rho : ℂ)^2 := by
    apply (div_eq_iff (pow_ne_zero 2 hu)).mpr
    linear_combination -((rho : ℂ)^2 + rho - 1) * rho_sq
  have hsign : (rho : ℂ)+1 = (-1 : ℂ) * (rho : ℂ)^2 := by linear_combination rho_sq
  rw [hd, hinv, hsign, mul_pow, ← neg_one_mul x, map_mul, hp] at h
  have hcancel : ((-1 : ℂ)^k) * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  linear_combination h + (χ x * ((rho : ℂ)^2)^k) * hcancel

end WeightTwoCusps.CharacterDimension

