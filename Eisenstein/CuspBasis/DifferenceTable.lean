module

public import Eisenstein.CuspBasis.CyclotomicTables
public import Eisenstein.CuspBasis.Search.SplitBoundary
public import Eisenstein.TorsionWeightOneRealization

/-! # A Fourier table for a cuspidal split Hecke difference -/

@[expose] public noncomputable section

open UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

variable {N k m : ℕ} [NeZero N] [NeZero m] {χ : DirichletCharacter ℂ N} {p : ℕ+} {f : ℍ → ℂ}

def differenceForm (hk : 0 < k) (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (a : CharacterRealization k χ f) : cuspFormsWithCharacter k χ :=
  (splitHeckeDifference_mem_range hp hs hk a.val).choose

/-- Apply the split Hecke coefficient formula, including its second term at multiples of p. -/
def differenceCoeff (k p : ℕ) (xs : List Poly) (n : ℕ) : Poly :=
  let v i := xs[i]?.getD []
  Poly.add (Poly.add (v (p*n)) (if p ∣ n then Poly.scale (p^(k-1) : ℕ) (v (n/p)) else []))
    (Poly.scale (-(1 + p^(k-1) : ℕ) : ℚ) (v n))

def differenceTable (hk : 0 < k) (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (a : CharacterRealization k χ f) {prec : ℕ} (t : FourierTable m prec f) (last : ℕ)
    (enough : (p : ℕ) * last < prec) :
    FourierTable m (last + 1) ((differenceForm hk hp hs a).val : ℍ → ℂ) where
  rows := (List.range (last + 1)).map (differenceCoeff k p t.rows)
  analytic := ModularFormClass.analyticAt_cuspFunction_zero _ one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  correct := by
    have hform := (splitHeckeDifference_mem_range hp hs hk a.val).choose_spec
    let g := differenceForm hk hp hs a
    have coeff (n : ℕ) (hn : n < prec) : (qExpansion 1 (a.val.val : ℍ → ℂ)).coeff n =
        cyclotomicValue m (t.rows[n]?.getD []) := by
      have len : prec = t.rows.length := by simpa using congrArg List.length t.correct
      rw [a.property, coeff_of_prefix t.correct n hn, List.getElem_map,
        List.getElem?_eq_getElem (len ▸ hn), Option.getD_some]
    rw [first_coeffs_eq_map_range, List.map_map]
    refine List.map_congr_left fun n hn ↦ ?_
    have small := Nat.le_of_lt_succ (List.mem_range.mp hn)
    have big := (Nat.mul_le_mul_left (p : ℕ) small).trans_lt enough
    have low := (Nat.le_mul_of_pos_left n p.pos).trans_lt big
    let eq := (mul_one (a.val.val : ℍ → ℂ)).symm
    have he := qExpansion_productColumn_split_coeff hk hp hs a.val eq n
    rw [productColumn_eq_heckeTNat hk hp hs a.val eq, mul_one] at he
    change (qExpansion 1 ((splitHeckeColumn hp a.val).val : ℍ → ℂ)).coeff n = _ at he
    change (qExpansion 1 (g.val : ℍ → ℂ)).coeff n = cyclotomicValue m (differenceCoeff k p t.rows n)
    let L := TauCeti.ModularForm.qExpansionLinearMap one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N) (k : ℤ)
    have eqCoeff := congrArg (fun z : modFormCharSpace k χ.toUnitHom ↦ (L z.val).coeff n) hform
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul,
      coe_cuspToModFormCharSpace, L,
      TauCeti.ModularForm.qExpansionLinearMap_apply, ModularFormClass.coe_modularForm] at eqCoeff
    refine eqCoeff.trans ?_
    simp only [he, smul_eq_mul, differenceCoeff,
      Poly.val_add, Poly.val_scale, coeff _ big, coeff _ low,
      coeff _ ((Nat.div_le_self ..).trans_lt low)]
    split <;> simp [Poly.val_scale] <;> ring

end WeightTwoCusps.Eisenstein.CuspBasis
