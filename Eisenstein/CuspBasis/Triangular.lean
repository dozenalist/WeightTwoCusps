module

public import Eisenstein.CuspBasis.Certificate
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Spanning from strictly increasing leading Fourier degrees -/

@[expose] public noncomputable section
open Module UpperHalfPlane
namespace WeightTwoCusps.Eisenstein

theorem beforeFirstDegree (f : UpperHalfPlane → ℂ) :
    ∀ n < 0, (qExpansion 1 f).coeff n = 0 := fun _ h ↦ (Nat.not_lt_zero _ h).elim

theorem beforeNextDegree {f : UpperHalfPlane → ℂ} {p : ℕ}
    (h : ∀ n < p, (qExpansion 1 f).coeff n = 0) (hp : (qExpansion 1 f).coeff p = 0) :
    ∀ n < p + 1, (qExpansion 1 f).coeff n = 0 := by
  intro n hn
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
  · exact h _ hlt
  · exact hp

/-- An echelon basis needs only the coefficients at and below each pivot.
The triangular determinant theorem supplies independence for every size. -/
def upperProductBasis {N w d : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (v : Fin d → ℍ → ℂ) (rows : Fin d → ℕ)
    (hm : ∀ i, ∃ f : cuspFormsWithCharacter w χ, (f.val : ℍ → ℂ) = v i)
    (hdim : finrank ℂ (cuspFormsWithCharacter w χ) ≤ d)
    (integral : Bool) (ht : HasIncreasingPivots v rows)
    (hi : if integral then ∀ i, HasIntegralExpansion (v i) else True) :
    Basis (Fin d) ℂ (cuspFormsWithCharacter w χ) := by
  let A : Matrix (Fin d) (Fin d) ℂ := fun i j ↦ (qExpansion 1 (v j)).coeff (rows i)
  have triangular : A.IsLowerTriangular := fun i j hij ↦ (ht.2 j).2 _ (ht.1 hij)
  have det : IsUnit A.det := by
    rw [Matrix.det_of_isLowerTriangular A triangular, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (ht.2 i).1)
  exact checkedProductBasis χ v rows A⁻¹ hm
    (fun i j ↦ congrFun (congrFun (A.nonsing_inv_mul det) i) j) hdim true integral ht hi

end WeightTwoCusps.Eisenstein
