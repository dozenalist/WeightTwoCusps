module

public import Eisenstein.CuspBasis.Search.Field
import Eisenstein.CuspBasis.Search.Sort
import all Eisenstein.CuspBasis.Search.LinearAlgebra

/-! # Echelon operations preserve the subspace of represented Fourier prefixes -/

@[expose] public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- A full column of the specified height with values in a complex subspace. -/
def RowIn (m h : ℕ) [NeZero m] (S : Submodule ℂ (Fin h → ℂ)) (v : Column) : Prop :=
  v.size = h ∧ (fun i : Fin h ↦ cyclotomicValue m v[i.val]!) ∈ S

namespace RowIn

variable {m h : ℕ} [NeZero m] {S : Submodule ℂ (Fin h → ℂ)} {v u : Column}
local notation "field" => ValueField.ofOrder m
local notation "val" => cyclotomicValue m

theorem scale (hv : RowIn m h S v) (c : Poly) : RowIn m h S (v.map ((field).mul c)) := by
  refine ⟨by simpa using hv.1, ?_⟩
  convert S.smul_mem (val c) hv.2 using 1
  ext i
  have hi : i.val < v.size := hv.1.symm ▸ i.isLt
  simp [getElem!_pos, hi, ValueField.eval_mul]

theorem addScaled (hv : RowIn m h S v) (hu : RowIn m h S u) (c : Poly) :
    RowIn m h S (v.zipWith (fun x y ↦ addVal x ((field).mul c y)) u) := by
  refine ⟨by simp [hv.1, hu.1], ?_⟩
  convert S.add_mem hv.2 (S.smul_mem (val c) hu.2) using 1
  ext i
  have hi : i.val < v.size := hv.1.symm ▸ i.isLt
  have hj : i.val < u.size := hu.1.symm ▸ i.isLt
  simp [getElem!_pos, hi, hj, eval_addVal, ValueField.eval_mul]

private theorem elim {p : Pivot} (hv : RowIn m h S v) (hp : RowIn m h S p.row) :
    RowIn m h S (eliminate field v p) := by
  simp only [eliminate]
  split
  · exact hv
  · exact hv.addScaled hp _

private theorem foldElim (hv : RowIn m h S v) {rows : Echelon}
    (hr : ∀ r ∈ rows, RowIn m h S r.row) :
    RowIn m h S (rows.foldl (eliminate field) v) :=
  Array.foldl_induction (fun _ b ↦ RowIn m h S b) hv
    (fun _ _ hb ↦ hb.elim (hr _ (Array.getElem_mem ..)))

private theorem orderPivots_preserves (P : Pivot → Prop) (rs : Echelon) (p : Pivot)
    (h : ∀ x ∈ rs.push p, P x) : ∀ x ∈ orderPivots rs p, P x := by
  intro x hx
  simp only [orderPivots] at hx
  split at hx
  · apply h
    simpa [Array.mem_push, or_comm] using hx
  · exact qsort_preserves _ _ _ h _ hx

/-- Every row retained by an insertion is obtained by linear operations on the inputs.
The pivot inverse may be treated as an arbitrary scalar for this direction. -/
theorem insert {rows out : Echelon} (height : ℕ) (hv : RowIn m h S v)
    (hr : ∀ r ∈ rows, RowIn m h S r.row)
    (ok : insertColumn field height rows v = .ok out) :
    ∀ r ∈ out, RowIn m h S r.row := by
  simp only [insertColumn, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  next i _ =>
    generalize hInv : (field).inverse _ = inv at ok
    cases inv with
    | error => contradiction
    | ok c =>
      cases ok
      have hp := (hv.foldElim hr).scale c
      apply orderPivots_preserves
      intro r hin
      have hm := Array.mem_push.mp hin
      rcases hm with hm | hm
      · obtain ⟨q, hq, e⟩ := Array.mem_map.mp hm
        rw [← e]
        exact (hr q hq).elim hp
      · rw [hm]
        exact hp
  next =>
    cases ok
    exact hr

end RowIn
end WeightTwoCusps.Eisenstein.CuspBasis.Search
