module

public import Eisenstein.CuspBasis.Search.FieldFaithful
public import Eisenstein.CuspBasis.Search.ReducedColumns
import all Eisenstein.CuspBasis.Search.ReducedColumns
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import Mathlib.LinearAlgebra.Span.Basic

/-! The zero residual test in the coordinate solver is a test for membership in
the span of its reduced pivot rows. Appended coordinate columns do not participate
in the test. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {m h : ℕ} [NeZero m]
local notation "val" => cyclotomicValue m
local notation "field" => ValueField.ofOrder m

def rowPrefix (m h : ℕ) [NeZero m] (v : Column) : Fin h → ℂ :=
  fun i => cyclotomicValue m v[i.val]!

/-- The ordinary reduced-pivot conditions, restricted to the equation rows. -/
structure ReducedPivots (m h : ℕ) [NeZero m] (rows : List Pivot) : Prop where
  height : ∀ p ∈ rows, h ≤ p.row.size
  index : ∀ p ∈ rows, p.index < h
  monic : ∀ p ∈ rows, cyclotomicValue m p.row[p.index]! = 1
  offDiagonal : ∀ p ∈ rows, ∀ q ∈ rows, p ≠ q → cyclotomicValue m p.row[q.index]! = 0

private theorem ReducedPivots.tail {p : Pivot} {ps : List Pivot}
    (r : ReducedPivots m h (p :: ps)) : ReducedPivots m h ps :=
  ⟨fun x hx => r.height x (List.mem_cons_of_mem _ hx),
   fun x hx => r.index x (List.mem_cons_of_mem _ hx),
   fun x hx => r.monic x (List.mem_cons_of_mem _ hx),
   fun x hx y hy => r.offDiagonal x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩

private def pivotStep (m h : ℕ) [NeZero m] (p : Pivot) : Module.End ℂ (Fin h → ℂ) where
  toFun x := fun i => x i - (if hi : p.index < h then x ⟨_, hi⟩ else 0) * rowPrefix m h p.row i
  map_add' x y := by
    funext i
    by_cases hi : p.index < h <;> simp [hi, Pi.add_apply, add_mul]
    ring
  map_smul' a x := by
    funext i
    by_cases hi : p.index < h <;> simp [hi, Pi.smul_apply, smul_eq_mul]
    ring

private def sweep (m h : ℕ) [NeZero m] : List Pivot → Module.End ℂ (Fin h → ℂ)
  | [] => LinearMap.id
  | p :: ps => (sweep m h ps).comp (pivotStep m h p)

private theorem eliminate_prefix {p : Pivot} {v : Column} (hv : h ≤ v.size)
    (hp : h ≤ p.row.size) (hi : p.index < h) :
    h ≤ (eliminate field v p).size ∧
      rowPrefix m h (eliminate field v p) = pivotStep m h p (rowPrefix m h v) := by
  by_cases empty : (Poly.scale (-1) v[p.index]!).isEmpty = true
  · simp only [eliminate, ite_eq_left empty]
    have zero := congrArg (cyclotomicValue m) (List.isEmpty_iff.mp empty)
    have hz : val v[p.index]! = 0 := by simpa [Poly.val_scale] using zero
    refine ⟨hv, ?_⟩
    funext i
    simp [pivotStep, hi, rowPrefix, hz]
  · simp only [eliminate, ite_eq_right empty]
    refine ⟨by simpa using le_min hv hp, ?_⟩
    funext i
    have hi₁ := lt_of_lt_of_le i.isLt hv
    have hi₂ := lt_of_lt_of_le i.isLt hp
    simp [rowPrefix, pivotStep, hi, getElem!_pos, hi₁, hi₂, eval_addVal, ValueField.eval_mul,
      Poly.val_scale, sub_eq_add_neg]

private theorem fold_prefix (ps : List Pivot) (r : ReducedPivots m h ps) (v : Column)
    (hv : h ≤ v.size) :
    rowPrefix m h (ps.foldl (eliminate field) v) = sweep m h ps (rowPrefix m h v) := by
  induction ps generalizing v with
  | nil => rfl
  | cons p ps ih =>
    have step := eliminate_prefix (m := m) hv (r.height p List.mem_cons_self)
      (r.index p List.mem_cons_self)
    exact (ih r.tail _ step.1).trans (congrArg (sweep m h ps) step.2)

def pivotSpan (m h : ℕ) [NeZero m] (ps : List Pivot) : Submodule ℂ (Fin h → ℂ) :=
  Submodule.span ℂ {x | ∃ p ∈ ps, x = rowPrefix m h p.row}

private theorem sweep_row (ps : List Pivot) (r : ReducedPivots m h ps) (q : Pivot) (hq : q ∈ ps) :
    sweep m h ps (rowPrefix m h q.row) = 0 := by
  induction ps with
  | nil => simp at hq
  | cons p ps ih =>
    have hi := r.index p List.mem_cons_self
    by_cases eq : q = p
    · subst q
      have h₁ := r.monic p List.mem_cons_self
      have zero : pivotStep m h p (rowPrefix m h p.row) = 0 := by
        funext i
        simp [pivotStep, hi, rowPrefix, h₁]
      simp [sweep, zero]
    · have hz := r.offDiagonal q hq p List.mem_cons_self eq
      have fixed : pivotStep m h p (rowPrefix m h q.row) = rowPrefix m h q.row := by
        funext i
        simp [pivotStep, hi, rowPrefix, hz]
      simpa only [sweep, LinearMap.comp_apply, fixed] using
        (ih r.tail (List.mem_cons.mp hq |>.resolve_left eq))

private theorem sub_sweep (ps : List Pivot) (S : Submodule ℂ (Fin h → ℂ))
    (rows : ∀ p ∈ ps, rowPrefix m h p.row ∈ S) (x : Fin h → ℂ) : x - sweep m h ps x ∈ S := by
  induction ps generalizing x with
  | nil => simp [sweep]
  | cons p ps ih =>
    let y := pivotStep m h p x
    have diff : x - y ∈ S := by
      have mem := S.smul_mem (if hi : p.index < h then x ⟨_,hi⟩ else 0) (rows p List.mem_cons_self)
      convert mem using 1
      funext i
      simp [y, pivotStep, Pi.smul_apply]
    have tail := ih (fun q hq => rows q (List.mem_cons_of_mem p hq)) y
    simpa only [sub_add_sub_cancel, sweep, LinearMap.comp_apply] using S.add_mem diff tail

/-- The kernel of the sequence of eliminations is exactly the pivot row span. -/
private theorem ker_sweep (ps : List Pivot) (r : ReducedPivots m h ps) :
    LinearMap.ker (sweep m h ps) = pivotSpan m h ps := by
  apply le_antisymm
  · intro x hx
    have hx' := LinearMap.mem_ker.mp hx
    simpa only [hx', sub_zero] using
      sub_sweep ps (pivotSpan m h ps) (fun p hp => Submodule.subset_span ⟨p,hp,rfl⟩) x
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    exact LinearMap.mem_ker.mpr (sweep_row ps r p hp)

/-- For any height and appended width, the executable coordinate solver on
reduced pivot rows accepts exactly the truncated columns in their span. -/
theorem solveColumn_isSome_iff_mem_span (rows : Echelon) (width : ℕ) (target : Column)
    (pivots : ReducedPivots m target.size rows.toList) :
    let v := residual field rows (target ++ Array.replicate width [])
    (∀ x ∈ v.extract 0 target.size,
      Poly.trim x = x ∧ x.length ≤ (ValueField.ofOrder m).lower.length) →
      ((solveColumn field rows width target).isSome = true ↔
        rowPrefix m target.size target ∈ pivotSpan m target.size rows.toList) := by
  intro v reduced
  rw [solveColumn_isSome_iff (m := m) rows width target reduced, ← ker_sweep _ pivots,
    LinearMap.mem_ker]
  have hv : target.size ≤ (target ++ Array.replicate width ([] : Poly)).size := by simp
  have reducedPrefix := fold_prefix rows.toList pivots _ hv
  have input : rowPrefix m target.size (target ++ Array.replicate width []) =
      rowPrefix m target.size target := by
    funext i
    have keep := lt_of_lt_of_le i.isLt hv
    change val (target ++ Array.replicate width ([] : Poly))[i.val]! = val target[i.val]!
    rw [getElem!_pos _ i.val keep, getElem!_pos target i.val i.isLt,
      Array.getElem_append_left i.isLt]
  rw [input] at reducedPrefix
  have he : rowPrefix m target.size v =
      sweep m target.size rows.toList (rowPrefix m target.size target) := by
    simpa [v, residual] using reducedPrefix
  rw [← he]
  change (∀ x ∈ v.extract 0 target.size, val x = 0) ↔ rowPrefix m target.size v = 0
  have height : target.size ≤ v.size := by
    change target.size ≤ (rows.foldl (eliminate field) (target ++ Array.replicate width [])).size
    apply Array.foldl_induction (as := rows) (f := eliminate field)
      (fun _ (w : Column) => target.size ≤ w.size) hv
    intro i w hw
    have mem := Array.getElem_mem_toList i.isLt
    exact (eliminate_prefix (m := m) hw (pivots.height _ mem) (pivots.index _ mem)).1
  constructor
  · intro all
    funext i
    have hmem : v[i.val]! ∈ v.extract 0 target.size := by
      have bound : i.val < (v.extract 0 target.size).size := by simp [Nat.min_eq_left height]
      simpa [getElem!_pos, lt_of_lt_of_le i.isLt height] using Array.getElem_mem bound
    exact all _ hmem
  · intro zero p hp
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hp
    have ht : i < target.size := lt_of_lt_of_le hi Array.size_extract_le
    simpa [rowPrefix, getElem!_pos, lt_of_lt_of_le ht height] using congrFun zero ⟨i,ht⟩

/-- The solve succeeds precisely on the row span when its *input* scalars have
canonical power-basis coordinates and its pivots are in reduced form. -/
theorem solveColumn_isSome_iff_mem_of_reduced (rows : Echelon) (width : ℕ) (target : Column)
    (pivots : ReducedPivots m target.size rows.toList)
    (hr : ∀ r ∈ rows, (ValueField.ofOrder m).ReducedColumn r.row)
    (ht : (ValueField.ofOrder m).ReducedColumn target) :
    (solveColumn field rows width target).isSome = true ↔
      rowPrefix m target.size target ∈ pivotSpan m target.size rows.toList := by
  have pos : 0 < (ValueField.ofOrder m).lower.length := by
    simpa [ValueField.ofOrder, TauCeti.length_cyclotomicCoeffs] using
      Nat.totient_pos.mpr (NeZero.pos m)
  have reduced := residual_reduced pos rows hr target ht width
  apply solveColumn_isSome_iff_mem_span rows width target pivots
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Array.mem_extract_iff_getElem.mp hx
  exact reduced _ (Array.getElem_mem _)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
