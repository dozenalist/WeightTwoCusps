module

public import Eisenstein.ProductBasisForm
public import TauCeti.NumberTheory.ModularForms.BoundedAtCusp
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence

/-! # Split-prime columns in the PARI product basis -/

@[expose] public noncomputable section

open Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane HeckeRing.GL2
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.Eisenstein

variable {N w : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {p : ℕ+}

private theorem upperTri_apply (k : ℤ) (F : ℍ → ℂ) (τ : ℍ) :
    heckeSlashUpperTri k p F τ =
      (∑ b ∈ Finset.range (p : ℕ), F (productArgument 1 b p τ)) / (p : ℕ) := by
  rw [heckeSlashUpperTri_apply, div_eq_inv_mul, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun b ↦ ((p : ℕ) : ℂ)⁻¹ * F (productArgument 1 b p τ))]
  apply Finset.sum_congr rfl
  intro b _
  rw [slash_upperTriRep_apply]
  congr 2
  apply UpperHalfPlane.ext
  simp [coe_upperTriRep_smul, productArgument]

/-- The two branches of `ep_terms` for a translated column sum to the bundled
Hecke operator. The split-prime condition makes the diamond scalar one. -/
theorem productColumn_eq_heckeTNat (hw : 0 < w) (hp : (p : ℕ).Prime)
    (hs : ((p : ℕ) : ZMod N) = 1)
    {F H : ℍ → ℂ} (f : modFormCharSpace (w : ℤ) χ.toUnitHom) (hf : ⇑f.val = F * H) :
    productColumn w p F H = ⇑(heckeTNat (w : ℤ) p f.val) := by
  have hc := (ZMod.isUnit_iff_coprime (p : ℕ) N).mp (hs ▸ isUnit_one)
  have hu : ZMod.unitOfCoprime (p : ℕ) hc = 1 := Units.ext hs
  have hp1 : p ≠ 1 := fun h ↦ hp.ne_one (congrArg PNat.val h)
  have hpow : ((w : ℤ) - 1) = ((w - 1 : ℕ) : ℤ) := by omega
  rw [heckeTNat_def, coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
    (w : ℤ) hp hc χ.toUnitHom f.property, hu, map_one, Units.val_one, one_smul, hf]
  funext τ
  rw [productColumn, ite_eq_right hp1, Pi.add_apply, upperTri_apply, scaleRep_def,
    TauCeti.slash_natDiagGL_d_one_apply, hpow, zpow_natCast, add_comm]
  congr 2
  apply congrArg (F * H)
  apply UpperHalfPlane.ext
  simp [productArgument, TauCeti.coe_scaleGL_smul]

/-- Bundle a translated product on the same level with its original character. -/
def splitHeckeColumn (hp : (p : ℕ).Prime) (f : modFormCharSpace (w : ℤ) χ.toUnitHom) :
    modFormCharSpace (w : ℤ) χ.toUnitHom :=
  ⟨heckeTNat (w : ℤ) p f.val, heckeTNat_mem_modFormCharSpace _ _ hp f.property⟩

/-- `ep_column`'s coefficient rule, including the constant row and indices
indivisible by the prime. -/
theorem qExpansion_productColumn_split_coeff (hw : 0 < w) (hp : (p : ℕ).Prime)
    (hs : ((p : ℕ) : ZMod N) = 1)
    {F H : ℍ → ℂ} (f : modFormCharSpace (w : ℤ) χ.toUnitHom) (hf : ⇑f.val = F * H) (n : ℕ) :
    (qExpansion 1 (productColumn w p F H)).coeff n =
      (qExpansion 1 (F * H)).coeff ((p : ℕ) * n) +
        if (p : ℕ) ∣ n then ((p : ℕ) : ℂ) ^ (w-1) * (qExpansion 1 (F * H)).coeff (n / p)
        else 0 := by
  have hc := (ZMod.isUnit_iff_coprime (p : ℕ) N).mp (hs ▸ isUnit_one)
  have hu : ZMod.unitOfCoprime (p : ℕ) hc = 1 := Units.ext hs
  have hpow : ((w : ℤ) - 1) = ((w - 1 : ℕ) : ℤ) := by omega
  rw [productColumn_eq_heckeTNat hw hp hs f hf, heckeTNat_def,
    qExpansion_coeff_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
      (w : ℤ) hp hc χ.toUnitHom f.property n, hu, map_one, Units.val_one, one_mul, hf,
    hpow, zpow_natCast]

/-- The diagonal and the `p` upper triangular matrices in a GP Hecke column. -/
def splitHeckeRep (p : ℕ+) : Option (Fin p) → GL (Fin 2) ℚ
  | none => scaleRep p
  | some b => upperTriRep p b

open scoped Topology
open Filter ModularForm

/-- Transport the constant term at any cusp through all `p+1` translates.
For each representative `Mᵢ`, the certificate supplies a determinant-one cusp
matrix `δᵢ` and an upper triangular factor `Uᵢ` satisfying `Mᵢ γ = δᵢ Uᵢ`.
All contributions are therefore explicit multiples of ordinary cusp constants. -/
theorem constantTermAt_splitHeckeColumn (hp : (p : ℕ).Prime)
    (hs : ((p : ℕ) : ZMod N) = 1) (f : modFormCharSpace (w : ℤ) χ.toUnitHom)
    (γ : SL(2, ℤ)) (δ : Option (Fin p) → SL(2, ℤ))
    (U : Option (Fin p) → GL (Fin 2) ℝ)
    (hm : ∀ i, Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (splitHeckeRep p i) * mapGL ℝ γ =
      mapGL ℝ (δ i) * U i) (hu : ∀ i, U i 1 0 = 0)
    (hd : ∀ i, ((U i).det : ℝ) = (p : ℕ)) :
    constantTermAt γ (splitHeckeColumn hp f).val =
      ∑ i, constantTermAt (δ i) f.val * ((p : ℕ) : ℂ) ^ ((w : ℤ) - 1) *
        ((U i) 1 1 : ℂ) ^ (-(w : ℤ)) := by
  classical
  have hc := (ZMod.isUnit_iff_coprime (p : ℕ) N).mp (hs ▸ isUnit_one)
  have he : ZMod.unitOfCoprime (p : ℕ) hc = 1 := Units.ext hs
  have hecke : ⇑(splitHeckeColumn hp f).val =
      ∑ i : Option (Fin p), ⇑f.val ∣[(w : ℤ)] splitHeckeRep p i := by
    change ⇑(heckeTNat (w : ℤ) p f.val) = _
    rw [heckeTNat_def,
      coe_heckeSlashGamma1ModularFormEnd_diagCosetGamma1_of_mem_modFormCharSpace
        _ hp hc _ f.property, he, map_one, Units.val_one, one_smul, Fintype.sum_option, add_comm]
    simp only [heckeSlashUpperTri_def, splitHeckeRep]
  apply tendsto_nhds_unique (tendsto_translate_constantTermAt γ _)
  rw [coe_translate, hecke, SlashAction.sum_slash]
  simp only [Finset.sum_fn]
  apply tendsto_finsetSum
  intro i _
  have hpos : 0 < ((U i : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hd]
    exact_mod_cast p.pos
  have hl := TauCeti.tendsto_slash_atImInfty_of_upperTriangular (w : ℤ) (U i) (hu i)
    (tendsto_translate_constantTermAt (δ i) f.val)
  simpa only [coe_translate, rat_slash, ← SlashAction.slash_mul, hm,
    σ_eq_refl_of_det_pos hpos, ContinuousAlgEquiv.refl_apply, hd,
    abs_of_nonneg (Nat.cast_nonneg (p : ℕ) : (0 : ℝ) ≤ (p : ℕ)),
    Complex.ofReal_natCast] using hl

end WeightTwoCusps.Eisenstein
