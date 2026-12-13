module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

/-! # Reduced matrices of determinant `n`

These are the matrices `H(n)` in equation (5) of Borisov and Gunnells,
[Toric modular forms of higher weight](https://arxiv.org/abs/math/0203242).
-/

public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The four entries are stored in row order. Both off-diagonal entries may vanish. -/
def reducedHeckeMatrices (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let s := Finset.range (n + 1)
  (s ×ˢ s ×ˢ s ×ˢ s).filter fun (a, b, c, d) => b < a ∧ c < d ∧ a * d = n + b * c

@[simp]
theorem mem_reducedHeckeMatrices {n a b c d : ℕ} :
    (a, b, c, d) ∈ reducedHeckeMatrices n ↔ b < a ∧ c < d ∧ a * d = n + b * c := by
  simp only [reducedHeckeMatrices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨hb, hc, eq⟩ := h
  have ha : a ≤ n := by nlinarith
  have hd : d ≤ n := by nlinarith
  omega

end WeightTwoCusps.Eisenstein.CuspBasis.Search
