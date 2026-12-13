module

public import Eisenstein.CuspBasis.Search.FieldFaithful
import all Eisenstein.CuspBasis.CyclotomicPrefix
import all Eisenstein.CuspBasis.Search.LinearAlgebra

/-! Canonical power-basis coordinates are preserved through residual computation. -/

public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

def ValueField.Reduced (f : ValueField) (x : Poly) : Prop :=
  Poly.trim x = x ∧ x.length ≤ f.lower.length

private theorem length_add (x y : Poly) : (Poly.add x y).length = max x.length y.length := by
  induction x generalizing y with
  | nil => simp [Poly.add]
  | cons a x ih => cases y <;> simp [Poly.add, ih, Nat.succ_max_succ]

private theorem length_trim (v : Poly) : (Poly.trim v).length ≤ v.length := by
  induction v with
  | nil => simp [Poly.trim]
  | cons a v ih =>
    rw [Poly.trim]
    split <;> simp_all

private theorem trim_idem (x : Poly) : Poly.trim (Poly.trim x) = Poly.trim x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    by_cases h : a = 0 ∧ Poly.trim x = []
    · simp [Poly.trim, h]
    · simp [Poly.trim, h, ih]

private theorem trim_map {s : ℚ} (hs : s ≠ 0) (x : Poly) :
    Poly.trim (x.map (s * ·)) = (Poly.trim x).map (s * ·) := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    by_cases h : a = 0 ∧ Poly.trim x = [] <;> simp [Poly.trim, ih, hs, h]

private theorem length_reduce (l x : Poly) (pos : 0 < l.length) :
    (Poly.reduce l x).length ≤ l.length := by
  induction x with
  | nil => simp [Poly.reduce]
  | cons c x ih =>
    let p := c :: Poly.reduce l x
    change (if p.length ≤ l.length then p else
      Poly.add (p.take l.length) (Poly.mul (p.drop l.length) l)).length ≤ l.length
    split
    · assumption
    · have plen : p.length ≤ l.length + 1 := Nat.succ_le_succ ih
      have one : (p.drop l.length).length = 1 := by simp only [List.length_drop]; omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp one
      rw [ha, length_add, List.length_take]
      apply max_le (Nat.min_le_left ..)
      simp only [Poly.mul, length_add, List.length_cons, List.length_nil]
      apply max_le _ pos
      unfold Poly.scale
      split <;> simp

theorem ValueField.reduced_nil (f : ValueField) : f.Reduced [] := ⟨rfl, Nat.zero_le _⟩

theorem ValueField.Reduced.scale {f : ValueField} {x : Poly} (hx : f.Reduced x) (s : ℚ) :
    f.Reduced (Poly.scale s x) := by
  by_cases hs : s = 0
  · simpa [Poly.scale, hs] using f.reduced_nil
  · exact ⟨by simp [Poly.scale, hs, trim_map hs, hx.1], by simpa [Poly.scale, hs] using hx.2⟩

theorem ValueField.Reduced.add {f : ValueField} {x y : Poly} (hx : f.Reduced x) (hy : f.Reduced y) :
    f.Reduced (addVal x y) :=
  ⟨trim_idem _, (length_trim _).trans ((length_add x y) ▸ max_le hx.2 hy.2)⟩

theorem ValueField.Reduced.mul {f : ValueField} (pos : 0 < f.lower.length) {x y : Poly}
    (hx : f.Reduced x) (hy : f.Reduced y) : f.Reduced (f.mul x y) := by
  unfold ValueField.mul
  split <;> first
  | exact f.reduced_nil
  | exact hx.scale _
  | exact hy.scale _
  | exact ⟨trim_idem _, (length_trim _).trans (length_reduce _ _ pos)⟩

def ValueField.ReducedColumn (f : ValueField) (v : Column) : Prop := ∀ x ∈ v, f.Reduced x

theorem ValueField.ReducedColumn.eliminate {f : ValueField} (pos : 0 < f.lower.length)
    {v : Column} {p : Pivot} (hv : f.ReducedColumn v) (hp : f.ReducedColumn p.row) :
    f.ReducedColumn (Search.eliminate f v p) := by
  simp only [Search.eliminate]
  split
  · exact hv
  · have coeff : f.Reduced v[p.index]! := by
      by_cases hi : p.index < v.size
      · rw [getElem!_pos v p.index hi]
        exact hv _ (Array.getElem_mem hi)
      · rw [getElem!_neg v p.index hi]
        exact f.reduced_nil
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
    have bounds : i < v.size ∧ i < p.row.size := by simpa using hi
    rw [Array.getElem_zipWith]
    exact (hv _ (Array.getElem_mem bounds.1)).add
      ((coeff.scale (-1)).mul pos (hp _ (Array.getElem_mem bounds.2)))

/-- The augmented target and its residual have canonical entries throughout
the coordinate solve. This discharges the semantic zero-test's input condition. -/
theorem residual_reduced {f : ValueField} (pos : 0 < f.lower.length) (rows : Echelon)
    (hp : ∀ r ∈ rows, f.ReducedColumn r.row) (target : Column) (ht : f.ReducedColumn target)
    (width : ℕ) : f.ReducedColumn (residual f rows (target ++ Array.replicate width [])) := by
  apply Array.foldl_induction (fun _ v => f.ReducedColumn v)
  · intro x hx
    rcases Array.mem_append.mp hx with hin | hin
    · exact ht x hin
    · obtain rfl : x = [] := (Array.mem_replicate.mp hin).2
      exact f.reduced_nil
  · intro i v hv
    exact hv.eliminate pos (hp _ (Array.getElem_mem i.isLt))

end WeightTwoCusps.Eisenstein.CuspBasis.Search
