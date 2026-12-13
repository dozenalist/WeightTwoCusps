module

public import Eisenstein.CuspBasis.Search.Sparse
import all Eisenstein.CuspBasis.Search.LinearAlgebra

/-! # The residual and product coordinates of an augmented column solve -/

public noncomputable section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {m : ℕ} [NeZero m]
local notation "val" => cyclotomicValue m

private def graph (h : ℕ) (cols : Array Column) : Submodule ℂ (Fin (h + cols.size) → ℂ) where
  carrier := {v | ∀ i : Fin h, v ⟨i, by omega⟩ =
    ∑ j : Fin cols.size, v ⟨h + j, by omega⟩ * val cols[j][i.val]!}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha i, hb i]
  smul_mem' := by
    intro c a ha i
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha i]

private theorem augmented_graph {h} {cols : Array Column} (sizes : ∀ c ∈ cols, c.size = h)
    (j : Fin cols.size) :
    RowIn m (h + cols.size) (graph (m := m) h cols) (augmentedColumn cols j) := by
  have hs := sizes _ (Array.getElem_mem j.isLt)
  refine ⟨by simp [augmentedColumn, hs], fun i => ?_⟩
  have coeff (t : Fin cols.size) :
      val (augmentedColumn cols j)[h+t.val]! = if j = t then 1 else 0 := by
    have ht : h + t.val < h + cols.size := by omega
    simp [augmentedColumn, getElem!_pos, hs, ht, Array.getElem_append_right,
      Array.getElem_setIfInBounds, Fin.ext_iff, apply_ite]
  change val (augmentedColumn cols j)[i.val]! = ∑ t : Fin cols.size,
    val (augmentedColumn cols j)[h+t.val]! * val cols[t][i.val]!
  simp only [coeff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [augmentedColumn, hs, getElem!_pos, Array.getElem_append_left, i.isLt,
    show i.val < h + cols.size by omega]

/-- Successful elimination solves all the original equations, including the nonpivot rows. -/
theorem solveColumn_sound {h : ℕ} {cols : Array Column} {rows : Echelon} {target sol : Column}
    (sizes : ∀ c ∈ cols, c.size = h) (height : target.size = h)
    (hr : coordinateRows (.ofOrder m) h cols = .ok rows)
    (ok : solveColumn (.ofOrder m) rows cols.size target = some sol) :
    sol.size = cols.size ∧ ∀ i : Fin h, val target[i.val]! =
      ∑ j : Fin cols.size, val sol[j.val]! * val cols[j][i.val]! := by
  let w := cols.size
  let f := ValueField.ofOrder m
  have valid (r : Pivot) (mem : r ∈ rows) : RowIn m (h+w) (graph (m := m) h cols) r.row :=
    (coordinateRows_generated hr r mem).rowIn (by
      rintro c ⟨j, rfl⟩; exact augmented_graph sizes j)
  let residual := rows.foldl (eliminate f) (target ++ Array.replicate w [])
  let affine (v : Column) := v.size = h+w ∧ ∀ i : Fin h,
    val v[i.val]! = val target[i.val]! +
      ∑ j : Fin w, val v[h+j.val]! * val cols[j][i.val]!
  have start : affine (target ++ Array.replicate w []) := by
    refine ⟨by simp [height], fun i => ?_⟩
    simp [getElem!_pos, height, Array.getElem_append_left, Array.getElem_append_right,
      i.isLt, show i.val < h + w by omega]
  have result : affine residual := by
    apply Array.foldl_induction (fun _ b => affine b) start
    intro j v hv
    let p := rows[j]
    obtain ⟨hp, hg⟩ := valid p (Array.getElem_mem j.isLt)
    let a := Poly.scale (-1) v[p.index]!
    change affine (if a.isEmpty then v else v.zipWith (fun x y => addVal x (f.mul a y)) p.row)
    split
    · exact hv
    · obtain ⟨hvlen, he⟩ := hv
      refine ⟨by simp [hvlen, hp], fun i => ?_⟩
      have at' (k : Nat) (hk : k < h+w) :
          val (v.zipWith (fun x y => addVal x (f.mul a y)) p.row)[k]! =
            val v[k]! + val a * val p.row[k]! := by
        simp [getElem!_pos, hvlen, hp, hk, eval_addVal, f, ValueField.eval_mul]
      have g := hg i
      change val p.row[i.val]! = ∑ t : Fin w, val p.row[h+t.val]! * val cols[t][i.val]! at g
      rw [at' _ (by omega), he i, g]
      have coord (t : Fin w) := at' (h+t.val) (by omega)
      simp_rw [coord, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
  change (if (residual.extract 0 target.size).any (!·.isEmpty) then none else
    some ((residual.extract target.size residual.size).map (Poly.scale (-1)))) = some sol at ok
  split at ok <;> try contradiction
  next hz =>
    cases ok
    obtain ⟨hs, he⟩ := result
    refine ⟨by simp [height, hs, w], fun i => ?_⟩
    have hi : i.val < h+w := by omega
    have lt : i.val < (residual.extract 0 target.size).size := by simp [height, hs]
    have empty := (Array.any_eq_false.mp (Bool.eq_false_iff.mpr hz)) i.val lt
    have zero : residual[i.val]! = [] := by
      simpa [getElem!_pos, hi, hs] using empty
    have eq := he i
    rw [zero, Poly.val_nil] at eq
    simpa [getElem!_pos, height, hs, w, Poly.val_scale, Finset.sum_neg_distrib] using
      (eq_neg_of_add_eq_zero_left eq.symm)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
