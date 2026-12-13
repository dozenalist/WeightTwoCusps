module

public import Eisenstein.CuspBasis.Search.ToricHeckeSymbols
import all Eisenstein.CuspBasis.Search.ToricHeckeSymbols

/-! # Manin relations and polynomial expansion for toric periods -/

public noncomputable section
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint MvPolynomial MulOpposite
open TauCeti TauCeti.ModularSymbols ModularGroup Finset
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N w : ℕ}

/-- The homogeneous coefficient of a toric Manin symbol on a general edge. -/
def toricEdge (N w : ℕ) (c d : ℤ) (α β : OnePoint ℚ) : ModularSymbols ℂ (Gamma1 N) w :=
  maninEdge N w ![(c : ZMod N), d] α β (linearFormPow ℂ w d (-c))

theorem toricEdge_mul (N w : ℕ) (δ : SL(2, ℤ)) (c d : ℤ) (α β : OnePoint ℚ) :
    toricEdge N w c d (mapGL ℚ δ • α) (mapGL ℚ δ • β) =
      toricEdge N w (c * δ 0 0 + d * δ 1 0) (c * δ 0 1 + d * δ 1 1) α β := by
  unfold toricEdge
  rw [maninEdge_mul]
  congr 2
  · funext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  · apply Subtype.ext
    simp only [coe_binaryFormRep_apply, coe_linearFormPow, map_pow, map_sub, map_mul,
      linearSubst_X, algHom_C, algebraMap_eq, Fin.sum_univ_two, Matrix.map_apply,
      Int.cast_add, Int.cast_mul, map_add, map_neg]
    congr 1
    ring

theorem toricEdge_add (N w : ℕ) (c d : ℤ) (α β γ : OnePoint ℚ) :
    toricEdge N w c d α β + toricEdge N w c d β γ = toricEdge N w c d α γ :=
  maninEdge_add _ _ _ _ _

@[simp]
theorem toricEdge_self (N w : ℕ) (c d : ℤ) (α : OnePoint ℚ) :
    toricEdge N w c d α α = 0 := maninEdge_self _ _ _

private theorem rotate (N w : ℕ) (x y : ℤ) :
    toricManinSymbol N w x y = -toricManinSymbol N w y (-x) := by
  have h := toricEdge_mul N w S x y ∞ (0 : ℚ)
  simp only [mapGL_S_smul_infty, mapGL_S_smul_zero, Fin.isValue, coe_S, Int.reduceNeg, of_apply,
    cons_val', cons_val_zero, cons_val_fin_one, mul_zero, cons_val_one, mul_one, zero_add, mul_neg,
    add_zero] at h
  change toricEdge N w x y ∞ (0 : ℚ) = -toricEdge N w y (-x) ∞ (0 : ℚ)
  rw [← h, eq_neg_iff_add_eq_zero, toricEdge_add, toricEdge_self]

private theorem split_edge (N w : ℕ) (x y : ℤ) :
    toricManinSymbol N w x y =
      toricManinSymbol N w x (x + y) + toricManinSymbol N w (x + y) y := by
  have left := toricEdge_mul N w T x y ∞ (0 : ℚ)
  let δ : SL(2, ℤ) := ⟨!![1,0;1,1], by simp⟩
  have right := toricEdge_mul N w δ x y ∞ (0 : ℚ)
  simp only [mapGL_T_smul_infty, mapGL_T_smul_coe, zero_add, Fin.isValue, coe_T, of_apply,
    cons_val', cons_val_zero, cons_val_fin_one, mul_one, cons_val_one, mul_zero, add_zero] at left
  have hδ : (mapGL ℚ δ).val = !![1,0;1,1] := by
    rw [coe_mapGL_int_rat_fin_two]
    simp [δ]
  have right' : toricEdge N w x y (1 : ℚ) (0 : ℚ) = toricEdge N w (x + y) y ∞ (0 : ℚ) := by
    simp only [smul_infty_eq_ite, smul_some_eq_ite, hδ] at right
    simpa [δ] using right
  change toricEdge N w x y ∞ (0 : ℚ) =
    toricEdge N w x (x + y) ∞ (0 : ℚ) + toricEdge N w (x + y) y ∞ (0 : ℚ)
  rw [← left, ← right', toricEdge_add]

variable {k : ℤ} [NeZero N] (hk : k = (w : ℤ) + 2)
  (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k)

theorem toricManinPeriod_even (x y : ℤ) :
    toricManinPeriod hk f x (-y) = toricManinPeriod hk f x y := by
  simp only [toricManinPeriod]
  rw [rotate N w x (-y), rotate N w (-y) (-x), rotate N w (-x) (-y),
    neg_neg x, rotate N w (-y) x, neg_neg y, neg_neg, neg_neg, add_comm]

theorem toricManinPeriod_swap (x y : ℤ) :
    toricManinPeriod hk f x y = -toricManinPeriod hk f y x := by
  simp only [toricManinPeriod]
  rw [rotate N w x y, rotate N w y (-x), rotate N w (-x) (-y),
    rotate N w (-x) y, neg_neg x]
  simp only [map_neg]
  ring

theorem toricManinPeriod_triangle (x y : ℤ) :
    toricManinPeriod hk f x (x + y) =
      toricManinPeriod hk f x y + toricManinPeriod hk f y (x + y) := by
  have r := split_edge N w (-x) (x + y)
  rw [neg_add_cancel_left] at r
  simp only [toricManinPeriod]
  rw [r, split_edge N w x y, rotate N w (-y) (x + y), neg_neg]
  simp only [map_neg, map_add]
  ring

/-- The indexed polynomial expansion of the plus period, with coefficients depending only
on the residue classes of the arguments. -/
theorem toricManinPeriod_expansion :
    ∃ c : ℕ → ZMod N → ZMod N → ℂ, ∀ m n : ℤ, toricManinPeriod hk f m n =
      ∑ j ∈ range (w + 1), c j m n * (m : ℂ) ^ (w - j) * (n : ℂ) ^ j := by
  let L := periodMap ℂ (Gamma1 N) hk f
  let e (j : Fin (w + 1)) (x y : ZMod N) :=
    L (maninEdge N w ![x, y] ∞ (0 : ℚ) (binaryFormMonomialBasis ℂ w j))
  refine ⟨fun i x y =>
    let j : Fin (w + 1) := ⟨w - i, by omega⟩
    (w.choose j : ℂ) * (e j x y + (-1 : ℂ) ^ (j : ℕ) * e j (-x) y) / 2, ?_⟩
  intro m n
  simp only [toricManinPeriod, toricManinSymbol, linearFormPow_eq_sum, map_sum,
    _root_.map_smul, smul_eq_mul, ← sum_add_distrib, Int.cast_neg, neg_neg, sum_div]
  refine sum_bij (fun j _ => w - (j : ℕ)) (by intros; simp) ?_ ?_ ?_
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro i hi
    rw [mem_range] at hi
    exact ⟨⟨w - i, by omega⟩, mem_univ _, by simp; omega⟩
  · intro j _
    have hj : w - (w - (j : ℕ)) = j := by omega
    dsimp only [e, L]
    rw [show (⟨w - (w - (j : ℕ)), by omega⟩ : Fin (w + 1)) = j from Fin.ext hj, hj,
      neg_pow]
    ring

end WeightTwoCusps.Eisenstein.CuspBasis.Search
