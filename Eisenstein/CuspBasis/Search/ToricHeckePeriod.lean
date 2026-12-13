module

public import Eisenstein.CuspBasis.Search.ToricHeckeChains
public import Eisenstein.CuspBasis.Search.ToricHeckeNewform
import all Eisenstein.CuspBasis.Search.ToricHeckeSymbols
import all Eisenstein.CuspBasis.Search.ToricHeckeRelations
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-! # The Manin sum for a newform

The identity from §5.5 of Borisov and Gunnells,
[Toric modular forms of higher weight](https://arxiv.org/abs/math/0203242).
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint MvPolynomial MulOpposite
open TauCeti TauCeti.ModularSymbols Finset HeckeRing.GL2 HeckeRing.GLn UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N w : ℕ} [NeZero N] {k : ℤ} (hk : k = (w : ℤ) + 2)
  (g : Newform N k)

private theorem edge_period (d : ℕ) (t : ℚ) :
    periodMap ℂ (Gamma1 N) hk g.toCuspForm (toricEdge N w 0 d ∞ t) =
      (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ N) d *
        cuspIntegral (periodIntegrand g.toCuspForm (linearFormPow ℂ w d 0)) t ∞ := by
  unfold toricEdge
  simp only [Int.cast_zero, Int.cast_natCast, neg_zero]
  by_cases hd : IsUnit (d : ZMod N)
  · obtain ⟨γ, hγ⟩ := Gamma0Map_toHomUnits_surjective hd.unit
    have hrow : (fun i => ((γ.val 1 i : ℤ) : ZMod N)) = ![0, (d : ZMod N)] := by
      funext i
      fin_cases i
      · exact Gamma0_mem.mp γ.property
      · exact congrArg Units.val hγ
    have hpos : 0 < ((mapGL ℚ γ.val).val).det := by
      rw [← Matrix.GeneralLinearGroup.val_det_apply, det_mapGL, Units.val_one]
      exact one_pos
    rw [maninEdge_of_lift γ.val hrow, periodMap_symbol, ← cuspIntegral_slash _ hpos,
      periodIntegrand_slash_mapGL hk, binaryFormRep_binaryFormSLRep,
      ModularForm.SL_slash, TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      (mem_cuspFormCharSpace_iff_nebentypus k g.χ g.toCuspForm).mp g.mem_charSpace γ, hγ,
      periodIntegrand_smul_left, cuspIntegral_smul]
    exact congrArg (· * _) (MulChar.ofUnitHom_coe g.χ hd.unit).symm
  · have no : ¬∃ γ : SL(2, ℤ), (fun i => ((γ 1 i : ℤ) : ZMod N)) = ![0, (d : ZMod N)] := by
      rintro ⟨γ, hγ⟩
      have mem : γ ∈ Gamma0 N := Gamma0_mem.mpr (congrFun hγ 0)
      apply hd
      exact ⟨(Gamma0Map N).toHomUnits ⟨γ, mem⟩, congrFun hγ 1⟩
    rw [maninEdge, dite_eq_right no, LinearMap.zero_apply, map_zero,
      MulChar.map_nonunit _ hd, zero_mul]

private theorem upperTri_matrix {a d : ℕ} (hd : 0 < d) (b : Fin a) :
    (upperTriRep a b * (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ)).val =
      (!![(d : ℤ), (b : ℕ); 0, a] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) := by
  rw [Units.val_mul, coe_upperTriRep, natDiagGL_coe 2 ![d, 1]
    (fun i => by fin_cases i <;> simp [hd])]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem upperTri_pos {a d : ℕ} (hd : 0 < d) (b : Fin a) :
    0 < (upperTriRep a b * (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ)).val.det := by
  have ha : 0 < a := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt b.isLt)
  rw [upperTri_matrix hd b]
  simp [det_fin_two, hd, ha]

private theorem edge_slash {a d : ℕ} (hd : 0 < d) (b : Fin a) :
    periodMap ℂ (Gamma1 N) hk g.toCuspForm
        (toricEdge N w 0 d ∞ ((b : ℕ) / (a : ℚ) : ℚ)) =
      cuspIntegral (periodIntegrand
        ((MulChar.ofUnitHom g.χ : DirichletCharacter ℂ N) d •
          ((g.toCuspForm : ℍ → ℂ) ∣[k] (upperTriRep a b * (natDiagGL 2 ![d, 1] : GL (Fin 2) ℚ))))
        (linearFormPow ℂ w 1 0)) (0 : ℚ) ∞ := by
  rw [edge_period, periodIntegrand_smul_left, cuspIntegral_smul,
    cuspIntegral_periodIntegrand_slash hk _ _ (upperTri_matrix hd b) (upperTri_pos hd b)]
  have ha : 0 < a := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt b.isLt)
  have hP := binaryFormRep_adjugate_linearFormPow (R := ℂ) (w := w)
    (!![(d : ℤ), (b : ℕ); 0, a] : Matrix (Fin 2) (Fin 2) ℤ) ![1,0]
  simp only [cons_val_zero, cons_val_fin_one, cons_val_one] at hP
  rw [hP, smul_some_eq_ite, smul_infty_eq_ite, upperTri_matrix hd b]
  simp [mulVec, dotProduct, Fin.sum_univ_two, ha.ne']

private theorem base_period :
    toricManinPeriod hk g.toCuspForm 0 1 =
      cuspIntegral (periodIntegrand g.toCuspForm (linearFormPow ℂ w 1 0)) (0 : ℚ) ∞ := by
  simp only [toricManinPeriod, neg_zero, add_self_div_two]
  simpa [toricManinSymbol, toricEdge] using edge_period hk g 1 0

/-- The determinant-`n` sum of plus periods is the `n`th Fourier coefficient times
the period of the unweighted edge from zero to infinity. -/
theorem sum_toricManinPeriod (n : ℕ+) :
    ∑ x ∈ reducedHeckeMatrices n, toricManinPeriod hk g.toCuspForm x.2.2.1 x.2.2.2 =
      toricManinPeriod hk g.toCuspForm 0 1 * (qExpansion 1 g.toCuspForm).coeff n := by
  let s := (n : ℕ).divisors.sigma (fun d => (univ : Finset (Fin ((n : ℕ) / d))))
  let F := fun x : Σ d : ℕ, Fin ((n : ℕ) / d) =>
    (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ N) x.1 •
      ((g.toCuspForm : ℍ → ℂ) ∣[k]
        (upperTriRep ((n : ℕ) / x.1) x.2 * (natDiagGL 2 ![x.1, 1] : GL (Fin 2) ℚ)))
  let P := linearFormPow ℂ w 1 0
  have hf : ∑ x ∈ s, F x = (qExpansion 1 g.toCuspForm).coeff n • (g.toCuspForm : ℍ → ℂ) := by
    rw [← newform_sum_upperTri]
    simp only [s, F, sum_sigma, heckeSlashUpperTri_def, SlashAction.sum_slash,
      SlashAction.slash_mul, smul_sum]
  have h₁ : 0 < (1 : GL (Fin 2) ℚ).val.det := by simp
  have hs : cuspIntegral (periodIntegrand (∑ x ∈ s, F x) P) (0 : ℚ) ∞ =
      ∑ x ∈ s, cuspIntegral (periodIntegrand (F x) P) (0 : ℚ) ∞ := by
    rw [periodIntegrand_sum_left]
    suffices h : ∀ x ∈ s, MeasureTheory.IntegrableOn (resToImagAxis
        (periodIntegrand (F x) P ∣[(2 : ℤ)] (1 : GL (Fin 2) ℚ))) (Set.Ioi 0) by
      simpa only [one_smul] using cuspIntegral_sum s h₁ h
    intro x hx
    have hd := Nat.pos_of_mem_divisors (mem_sigma.mp hx).1
    dsimp only [F]
    rw [SlashAction.slash_one, periodIntegrand_smul_left, resToImagAxis_smul,
      ← periodIntegrand_adjugate_slash hk g.toCuspForm P (upperTri_matrix hd x.2)
        (upperTri_pos hd x.2)]
    exact (integrableOn_resToImagAxis_periodIntegrand_slash g.toCuspForm hk _
      (upperTri_pos hd x.2)).smul _
  rw [sum_toricManinPeriod_edges, base_period, mul_comm, ← cuspIntegral_smul,
    ← periodIntegrand_smul_left, ← hf, hs]
  simp only [s, sum_sigma]
  refine sum_congr rfl fun d hd => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun b _ => edge_slash hk g (Nat.pos_of_mem_divisors hd) b

end WeightTwoCusps.Eisenstein.CuspBasis.Search
