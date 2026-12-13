module

public import Eisenstein.CuspBasis.Search.ReducedColumns
public import Eisenstein.CuspBasis.Search.Certificate
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.ReducedColumns
import all Eisenstein.CuspBasis.Search.LinearAlgebra

/-! Canonical power-basis entries in the input matrices of the Sturm selector. -/

public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

theorem ValueField.lower_length_pos (m : ℕ) [NeZero m] :
    0 < (ValueField.ofOrder m).lower.length := by
  simpa [ValueField.ofOrder, TauCeti.length_cyclotomicCoeffs] using
    Nat.totient_pos.mpr (NeZero.pos m)

theorem ValueField.ReducedColumn.getElem! {f : ValueField} {v : Column}
    (hv : f.ReducedColumn v) (i : ℕ) : f.Reduced v[i]! := by
  by_cases hi : i < v.size
  · rw [getElem!_pos v i hi]
    exact hv _ (Array.getElem_mem hi)
  · rw [getElem!_neg v i hi]
    exact f.reduced_nil

private theorem heckeCoeff_reduced {f : ValueField} {a : ℕ → Poly}
    (h : ∀ n, f.Reduced (a n)) (k p n : ℕ) : f.Reduced (heckeCoeff k p a n) := by
  unfold heckeCoeff
  split
  · exact h _
  · apply (h _).add
    split
    · exact (h _).scale _
    · exact f.reduced_nil

theorem columnReference_reduced (m : ℕ) [NeZero m] (ts : Tables) (c : ProductColumn)
    (d q : ℕ) : (ValueField.ofOrder m).ReducedColumn (columnReference (.ofOrder m ts) c d q) := by
  let f := ValueField.ofOrder m
  have product (a b n) : f.Reduced (productDiagonal f a b n) :=
    ⟨trim_idem _, (length_trim _).trans (length_reduce _ _ (ValueField.lower_length_pos m))⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  simp only [columnReference, heckeWindow, indexWindow, List.getElem_toArray, List.getElem_map,
    List.getElem_range]
  apply heckeCoeff_reduced
  intro n
  exact heckeCoeff_reduced (product _ _) _ _ n

theorem differenceRow_reduced {f : ValueField} {a b : Column}
    (ha : f.ReducedColumn a) (hb : f.ReducedColumn b) (k p : ℕ) :
    f.ReducedColumn (differenceRow k p a b) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  have bounds : i < a.size ∧ i < b.size := by simpa [differenceRow] using hi
  simp only [differenceRow, Array.getElem_zipWith]
  exact (ha _ (Array.getElem_mem bounds.1)).add ((hb _ (Array.getElem_mem bounds.2)).scale _)

theorem conditionColumn_reduced {f : ValueField} (pos : 0 < f.lower.length)
    {rs : Echelon} (hr : ∀ r ∈ rs, f.ReducedColumn r.row) {v : Column} (hv : f.ReducedColumn v)
    (pivots : Array ℕ) : f.ReducedColumn (conditionColumn f rs pivots v) := by
  intro x hx
  rcases Array.mem_append.mp hx with ha | hb
  · have red := residual_reduced pos rs hr v hv 0
    simpa using red x (by simpa using ha)
  · obtain ⟨i, _, rfl⟩ := Array.mem_map.mp hb
    exact hv.getElem! i

end WeightTwoCusps.Eisenstein.CuspBasis.Search
