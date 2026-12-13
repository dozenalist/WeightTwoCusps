module

public import Eisenstein.CuspBasis.HeckeColumn
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-! # The split Hecke difference vanishes at every cusp

Lift a cusp representative modulo the level to a matrix in `Γ(p)`. Conjugating
it by any integral Hecke representative of determinant `p` is then integral.
Modulo the level the representative is a power of `T`, so the conjugation
preserves the constant term. This also applies when the input is a Hecke
translate of a product.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 ModularForm
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.Eisenstein

private abbrev red (N : ℕ) := SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod N))

private theorem constantTermAt_congr {N : ℕ} [NeZero N] {k : ℤ} {g h : SL(2, ℤ)}
    (he : red N g = red N h) (f : ModularForm (Gamma1 N) k) :
    constantTermAt g f = constantTermAt h f := by
  have hm : g * h⁻¹ ∈ Gamma N := Gamma_mem'.mpr (by
    change red N (g * h⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel])
  simpa using constantTermAt_mul_left
    (Subgroup.mem_map_of_mem (mapGL ℝ) (Gamma_le_Gamma1 N hm)) h f

private abbrev IntMatrix := Matrix (Fin 2) (Fin 2) ℤ

private def repMatrix (p : ℕ+) : Option (Fin p) → IntMatrix
  | none => !![(p : ℤ), 0; 0, 1]
  | some b => !![1, (b.val : ℤ); 0, (p : ℤ)]

private def offset {p : ℕ+} : Option (Fin p) → ℤ
  | none => 0
  | some b => b.val

private theorem rep_det (p : ℕ+) (i : Option (Fin p)) : (repMatrix p i).det = (p : ℕ) := by
  cases i <;> simp [repMatrix, det_fin_two_of]

private theorem rep_mod {N : ℕ} {p : ℕ+} (hs : ((p : ℕ) : ZMod N) = 1)
    (i : Option (Fin p)) :
    (Int.castRingHom (ZMod N)).mapMatrix (repMatrix p i) =
      (red N (ModularGroup.T ^ offset i) : Matrix _ _ _) := by
  rw [red, map_apply_coe, ModularGroup.coe_T_zpow]
  cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [repMatrix, offset, hs]

/-- An integral matrix of determinant `p` conjugates `Γ(p)` into `SL₂(ℤ)`. -/
private theorem integral_conjugate {p : ℕ+} (A : IntMatrix) (hd : A.det = (p : ℕ))
    {g : SL(2, ℤ)} (hg : g ∈ Gamma p) :
    ∃ d : SL(2, ℤ), d.val * A = A * g.val := by
  have hz := congrArg Subtype.val (Gamma_mem'.mp hg)
  have hdiv (i j : Fin 2) : ((p : ℕ) : ℤ) ∣ (g.val - 1) i j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    have h := congrFun (congrFun hz i) j
    change ((g i j : ℤ) : ZMod p) = (1 : Matrix _ _ _) i j at h
    rw [Matrix.sub_apply, Int.cast_sub, sub_eq_zero]
    simpa only [Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero] using h
  choose B hB using hdiv
  let B' : IntMatrix := Matrix.of B
  have he : g.val = 1 + ((p : ℕ) : ℤ) • B' := by
    ext i j
    change g i j = (1 : IntMatrix) i j + (p : ℕ) * B i j
    have h := hB i j
    rw [Matrix.sub_apply] at h
    omega
  let D := 1 + A * B' * A.adjugate
  have hD : D * A = A * g.val := by
    dsimp only [D]
    rw [he, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, add_mul, one_mul,
      mul_assoc (A * B'), adjugate_mul, hd, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨⟨D, ?_⟩, hD⟩
  have h := congrArg Matrix.det hD
  rw [Matrix.det_mul, Matrix.det_mul, det_coe, mul_one, hd] at h
  exact mul_right_cancel₀ (by exact_mod_cast p.pos.ne') (h.trans (one_mul _).symm)

private abbrev realRep (p : ℕ+) (i : Option (Fin p)) :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (splitHeckeRep p i)

private theorem realRep_val (p : ℕ+) (i : Option (Fin p)) :
    (realRep p i).val = (Int.castRingHom ℝ).mapMatrix (repMatrix p i) := by
  cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [realRep, splitHeckeRep, repMatrix]

/-- The eigenvalue of the split Hecke operator on the constant term at an
arbitrary cusp, including the cusps inequivalent to infinity. -/
theorem constantTermAt_splitHecke {N w : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (hw : 0 < w) (f : modFormCharSpace (w : ℤ) χ.toUnitHom) (γ : SL(2, ℤ)) :
    constantTermAt γ (splitHeckeColumn hp f).val =
      (1 + ((p : ℕ) : ℂ) ^ (w - 1)) * constantTermAt γ f.val := by
  classical
  have hc := (ZMod.isUnit_iff_coprime (p : ℕ) N).mp (hs ▸ isUnit_one)
  obtain ⟨g, hg, he⟩ := exists_mem_Gamma_map_intCast_zmod_eq hc.symm (red N γ)
  choose δ hδ using fun i ↦ integral_conjugate (repMatrix p i) (rep_det p i) hg
  have hconst (i) : constantTermAt (δ i) f.val = constantTermAt g f.val := by
    let t := ModularGroup.T ^ offset i
    have hd : red N (δ i) * red N t = red N t * red N g := by
      apply Subtype.ext
      have h := congrArg (Int.castRingHom (ZMod N)).mapMatrix (hδ i)
      change (Int.castRingHom (ZMod N)).mapMatrix (δ i).val * _ =
        _ * (Int.castRingHom (ZMod N)).mapMatrix g.val
      simpa only [map_mul, rep_mod hs] using h
    have hd' : red N (δ i) = red N (t * g * t⁻¹) := by
      rw [map_mul, map_mul, map_inv, ← hd, mul_inv_cancel_right]
    rw [constantTermAt_congr hd']
    rw [show t⁻¹ = ModularGroup.T ^ (-offset i) by simp [t], constantTermAt_mul_T_zpow]
    exact constantTermAt_mul_left (Subgroup.mem_map_of_mem (mapGL ℝ)
      (T_zpow_mem_Gamma1 N _)) _ _
  have hmul (i) : realRep p i * mapGL ℝ g = mapGL ℝ (δ i) * realRep p i := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, realRep_val]
    exact (map_mul (Int.castRingHom ℝ).mapMatrix _ _).symm.trans
      ((congrArg (Int.castRingHom ℝ).mapMatrix (hδ i).symm).trans (map_mul _ _ _))
  have htri (i) : (realRep p i) 1 0 = 0 := by
    rw [realRep_val]
    cases i <;> simp [repMatrix]
  have hdet (i) : ((realRep p i).det : ℝ) = (p : ℕ) := by
    rw [GeneralLinearGroup.val_det_apply, realRep_val, ← RingHom.map_det, rep_det]
    simp
  rw [← constantTermAt_congr he, constantTermAt_splitHeckeColumn hp hs f g δ (realRep p)
    hmul htri hdet, ← constantTermAt_congr he, Fintype.sum_option]
  simp_rw [hconst]
  have hdiag (i) : (realRep p i).val 1 1 = if i.isNone then 1 else ((p : ℕ) : ℝ) := by
    rw [realRep_val]
    cases i <;> simp [repMatrix]
  simp only [hdiag, Option.isNone_none, Option.isNone_some, Bool.false_eq_true,
    ite_true, ite_false, Complex.ofReal_one, _root_.one_zpow, mul_one, Complex.ofReal_natCast,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpn : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.pos.ne'
  have hz : (w : ℤ) - 1 = ((w - 1 : ℕ) : ℤ) := by omega
  have hcancel : ((p : ℕ) : ℂ) ^ ((w : ℤ) - 1) * ((p : ℕ) : ℂ) ^ (-(w : ℤ)) =
      ((p : ℕ) : ℂ)⁻¹ := by
    rw [← zpow_add₀ hpn, show (w : ℤ) - 1 + -w = -1 by ring, _root_.zpow_neg_one]
  rw [mul_assoc (constantTermAt g f.val) _ _, hcancel, ← mul_assoc,
    mul_comm ((p : ℕ) : ℂ) (constantTermAt g f.val), mul_inv_cancel_right₀ hpn, hz, zpow_natCast]
  ring

/-- The precise cuspidal input to row reduction in the native search. -/
theorem splitHeckeDifference_mem_range {N w : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (hw : 0 < w) (f : modFormCharSpace (w : ℤ) χ.toUnitHom) :
    splitHeckeColumn hp f - (1 + ((p : ℕ) : ℂ) ^ (w - 1)) • f ∈
      LinearMap.range (cuspToModFormCharSpace (w : ℤ) χ.toUnitHom) := by
  apply (TauCeti.mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero _).mpr
  intro γ
  simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul, smul_eq_mul,
    constantTermAt_splitHecke hp hs hw, sub_self]

end WeightTwoCusps.Eisenstein
