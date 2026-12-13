module

public import Eisenstein.CuspBasis.Search.EchelonSpan
import all Eisenstein.CuspBasis.Search.EchelonSpan
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Init.Data.Array.QSort.Basic
import Init.Data.Vector.Perm

/-! Span and pivot invariants for the executable column insertion. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private theorem partitionLoop_perm {α : Type*} {n} (lt : α → α → Bool)
    (lo hi : Nat) (hhi : hi < n) (pivot : α) (v : Vector α n) (i k : Nat) (ilo ik w) :
    (Array.qpartition.loop lt lo hi hhi pivot v i k ilo ik w).2.Perm v := by
  fun_induction Array.qpartition.loop lt lo hi hhi pivot v i k ilo ik w with
  | case1 _ _ _ _ _ _ _ _ ih => exact ih.trans (Vector.swap_perm _ _)
  | case2 _ _ _ _ _ _ _ _ ih => exact ih
  | case3 => exact Vector.swap_perm (by omega) hhi

private theorem partition_perm {α : Type*} {n} (lt : α → α → Bool)
    (v : Vector α n) (lo hi : Nat) (w hlo hhi) :
    (Array.qpartition v lt lo hi w hlo hhi).2.Perm v := by
  unfold Array.qpartition
  apply (partitionLoop_perm ..).trans
  have step (as : Vector α n) (i j : Nat) (hi hj) (q : Prop) [Decidable q] :
      (if q then as.swap i j hi hj else as).Perm as := by
    split
    · exact Vector.swap_perm _ _
    · exact .rfl
  exact (step ..).trans ((step ..).trans (step ..))

private theorem sort_perm {α : Type*} {n} (lt : α → α → Bool)
    (v : Vector α n) (lo hi : Nat) (w hlo hhi) :
    (Array.qsort.sort lt v lo hi w hlo hhi).Perm v := by
  fun_induction Array.qsort.sort lt v lo hi w hlo hhi with
  | case1 v lo hi w hlo hhi _ _ _ _ eq _ =>
    simpa only [eq] using partition_perm lt v lo hi w hlo hhi
  | case2 v lo hi w hlo hhi _ _ _ _ eq _ ih _ ih' =>
    exact ih'.trans (ih.trans (by simpa only [eq] using partition_perm lt v lo hi w hlo hhi))
  | case3 => exact .rfl

private theorem mem_order {rs : Echelon} {p q : Pivot} :
    q ∈ (orderPivots rs p).toList ↔ q = p ∨ q ∈ rs.toList := by
  simp only [orderPivots]
  split
  · simp
  · simp only [Array.mem_toList_iff]
    have e : ((rs.push p).qsort (fun a b => a.index < b.index)).Perm (rs.push p) := by
      unfold Array.qsort
      split
      · exact .rfl
      · exact (sort_perm ..).toArray
    rw [e.mem_iff, Array.mem_push, or_comm]

variable {m h : ℕ} [NeZero m]
local notation "field" => ValueField.ofOrder m
local notation "val" => cyclotomicValue m
local notation "vec" => rowPrefix m h

private theorem eliminate_apply {v : Column} {p : Pivot} (hv : h ≤ v.size)
    (hp : h ≤ p.row.size) (hi : p.index < h) (j : Fin h) :
    vec (eliminate field v p) j = vec v j - vec v ⟨p.index, hi⟩ * vec p.row j :=
  by simpa [pivotStep, hi] using congrFun (eliminate_prefix (m := m) hv hp hi).2 j

private theorem fold_height (rs : Echelon) (r : ReducedPivots m h rs.toList)
    {v : Column} (hv : h ≤ v.size) : h ≤ (rs.foldl (eliminate field) v).size := by
  apply Array.foldl_induction (as := rs) (f := eliminate field)
    (fun _ (w : Column) => h ≤ w.size) hv
  intro i w hw
  have mem := Array.getElem_mem_toList i.isLt
  exact (eliminate_prefix (m := m) hw (r.height _ mem) (r.index _ mem)).1

private theorem sweep_fixed_at (ps : List Pivot) (r : ReducedPivots m h ps) (j : Fin h)
    (hz : ∀ p ∈ ps, vec p.row j = 0) (x : Fin h → ℂ) : sweep m h ps x j = x j := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [sweep, LinearMap.comp_apply, ih r.tail (fun q hq => hz q (List.mem_cons_of_mem _ hq))]
    simp [pivotStep, hz p List.mem_cons_self]

private theorem sweep_zero_at (ps : List Pivot) (r : ReducedPivots m h ps)
    (q : Pivot) (hq : q ∈ ps) (x : Fin h → ℂ) :
    sweep m h ps x ⟨q.index, r.index _ hq⟩ = 0 := by
  induction ps generalizing x with
  | nil => simp at hq
  | cons p ps ih =>
    rw [sweep, LinearMap.comp_apply]
    by_cases ht : q ∈ ps
    · exact ih r.tail ht _
    · obtain rfl : q = p := (List.mem_cons.mp hq).resolve_right ht
      rw [sweep_fixed_at ps r.tail ⟨q.index, r.index _ hq⟩ (fun t ht' =>
        r.offDiagonal _ (List.mem_cons_of_mem _ ht') _ List.mem_cons_self
          (fun he => ht (he ▸ ht')))]
      simp [pivotStep, r.index q List.mem_cons_self, rowPrefix, r.monic q List.mem_cons_self]

private theorem residual_zero_at (rs : Echelon) (r : ReducedPivots m h rs.toList)
    {v : Column} (hv : h ≤ v.size) (q : Pivot) (hq : q ∈ rs.toList) :
    vec (rs.foldl (eliminate field) v) ⟨q.index, r.index _ hq⟩ = 0 := by
  have eq := fold_prefix rs.toList r v hv
  simpa using (congrFun eq ⟨q.index, r.index _ hq⟩).trans (sweep_zero_at _ r q hq _)

private theorem residual_diff_mem (rs : Echelon) (r : ReducedPivots m h rs.toList)
    {v : Column} (hv : h ≤ v.size) :
    vec v - vec (rs.foldl (eliminate field) v) ∈ pivotSpan m h rs.toList := by
  have eq := fold_prefix rs.toList r v hv
  simpa [← eq] using sub_sweep rs.toList (pivotSpan m h rs.toList)
    (fun p hp => Submodule.subset_span ⟨p, hp, rfl⟩) (vec v)


private def clearPivot (m : ℕ) (p q : Pivot) : Pivot :=
  {q with row := eliminate (ValueField.ofOrder m) q.row p}

private theorem reordered_reduced (rs : Echelon) (r : ReducedPivots m h rs.toList)
    (p : Pivot) (hp : h ≤ p.row.size) (hi : p.index < h)
    (hone : vec p.row ⟨p.index, hi⟩ = 1)
    (hz : ∀ q (hq : q ∈ rs.toList), vec p.row ⟨q.index, r.index _ hq⟩ = 0) :
    ReducedPivots m h (orderPivots (rs.map (clearPivot m p)) p).toList := by
  classical
  let out := (orderPivots (rs.map (clearPivot m p)) p).toList
  have cases' {t : Pivot} (ht : t ∈ out) : t = p ∨ ∃ q ∈ rs.toList, t = clearPivot m p q := by
    rcases mem_order.mp ht with he | he
    · exact .inl he
    · simp only [Array.toList_map, List.mem_map] at he
      exact .inr (by obtain ⟨q, hq, eq⟩ := he; exact ⟨q, hq, eq.symm⟩)
  have atOld (q t : Pivot) (hq : q ∈ rs.toList) (ht : t ∈ rs.toList) :
      vec (clearPivot m p q).row ⟨t.index, r.index _ ht⟩ =
        vec q.row ⟨t.index, r.index _ ht⟩ := by
    simp [clearPivot, eliminate_apply (r.height _ hq) hp hi, hz t ht]
  have atNew (q : Pivot) (hq : q ∈ rs.toList) :
      vec (clearPivot m p q).row ⟨p.index, hi⟩ = 0 := by
    simp [clearPivot, eliminate_apply (r.height _ hq) hp hi, hone]
  constructor
  · intro t ht
    rcases cases' ht with rfl | ⟨q,hq,rfl⟩
    · exact hp
    · exact (eliminate_prefix (m := m) (r.height _ hq) hp hi).1
  · intro t ht
    rcases cases' ht with rfl | ⟨q,hq,rfl⟩
    · exact hi
    · exact r.index q hq
  · intro t ht
    rcases cases' ht with rfl | ⟨q,hq,rfl⟩
    · exact hone
    · exact (atOld q q hq hq).trans (r.monic _ hq)
  · intro t ht s hs ne
    rcases cases' ht with rfl | ⟨q,hq,rfl⟩ <;> rcases cases' hs with rfl | ⟨u,hu,rfl⟩
    · exact (ne rfl).elim
    · exact hz _ hu
    · exact atNew _ hq
    · exact (atOld _ _ hq hu).trans (r.offDiagonal q hq u hu (fun e => ne (e ▸ rfl)))

private theorem reordered_span_le (rs : Echelon) (r : ReducedPivots m h rs.toList)
    (p : Pivot) (hp : h ≤ p.row.size) (hi : p.index < h) (S : Submodule ℂ (Fin h → ℂ)) :
    pivotSpan m h (orderPivots (rs.map (clearPivot m p)) p).toList ≤ S ↔
      pivotSpan m h rs.toList ≤ S ∧ vec p.row ∈ S := by
  have eq (q : Pivot) (hq : q ∈ rs.toList) : vec (clearPivot m p q).row =
      vec q.row - (vec q.row ⟨p.index, hi⟩) • vec p.row := by
    funext j
    exact eliminate_apply (r.height _ hq) hp hi j
  constructor
  · intro le
    have mem (t : Pivot) (ht : t = p ∨ t ∈ (rs.map (clearPivot m p)).toList) :
        vec t.row ∈ S := le (Submodule.subset_span ⟨t, mem_order.mpr ht, rfl⟩)
    have hP := mem _ (.inl rfl)
    refine ⟨Submodule.span_le.mpr ?_, hP⟩
    rintro _ ⟨q,hq,rfl⟩
    have hq' := mem (clearPivot m p q) (.inr (by
      rw [Array.toList_map]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩))
    rw [eq q hq] at hq'
    simpa using S.add_mem hq' (S.smul_mem (vec q.row ⟨p.index, hi⟩) hP)
  · rintro ⟨le, hpS⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    rcases mem_order.mp ht with rfl | hm
    · exact hpS
    · simp only [Array.toList_map, List.mem_map] at hm
      obtain ⟨q,hq,rfl⟩ := hm
      rw [eq q hq]
      exact S.sub_mem (le (Submodule.subset_span ⟨q,hq,rfl⟩)) (S.smul_mem _ hpS)


private theorem size_order (rs : Echelon) (p : Pivot) : (orderPivots rs p).size = rs.size + 1 := by
  have hlen (xs : List Pivot) : (insertByIndex p xs).length = xs.length + 1 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases lt : p.index < a.index <;> simp [insertByIndex, lt, ih]
  simp only [orderPivots]
  split
  · simp [hlen]
  · unfold Array.qsort
    split <;> simp

open scoped Classical in
/-- An insertion either retains the previous row space or adjoins one independent
column. The hypothesis on inverses is only invoked for nonzero canonical pivots. -/
theorem insertColumn_complete (rs : Echelon) (r : ReducedPivots m h rs.toList)
    (rr : ∀ q ∈ rs, (field).ReducedColumn q.row)
    (v : Column) (hv : h ≤ v.size) (rv : (field).ReducedColumn v)
    (inverse : ∀ x, (field).Reduced x → x ≠ [] →
      ∃ c, (field).inverse x = .ok c ∧ (field).Reduced c ∧ val c * val x = 1) :
    ∃ out, insertColumn field h rs v = .ok out ∧ ReducedPivots m h out.toList ∧
      (∀ q ∈ out, (field).ReducedColumn q.row) ∧
      pivotSpan m h out.toList = pivotSpan m h rs.toList ⊔ Submodule.span ℂ {vec v} ∧
      (if vec v ∈ pivotSpan m h rs.toList then out.size = rs.size else out.size = rs.size + 1) := by
  classical
  let w := rs.foldl (eliminate field) v
  have hw : h ≤ w.size := fold_height rs r hv
  have pos : 0 < (field).lower.length := by
    simpa [ValueField.ofOrder, TauCeti.length_cyclotomicCoeffs] using
      Nat.totient_pos.mpr (NeZero.pos m)
  have rw' : (field).ReducedColumn w := by
    apply Array.foldl_induction (as := rs) (f := eliminate field)
      (fun _ (b : Column) => (field).ReducedColumn b) rv
    intro i b hb
    exact hb.eliminate pos (rr _ (Array.getElem_mem i.isLt))
  have mem : vec v ∈ pivotSpan m h rs.toList ↔ vec w = 0 := by
    rw [← ker_sweep _ r, LinearMap.mem_ker]
    have eq : vec w = sweep m h rs.toList (vec v) := by simpa [w] using fold_prefix rs.toList r v hv
    rw [eq]
  cases find : (w.extract 0 h).findIdx? (!·.isEmpty) with
  | none =>
    have zero : vec w = 0 := by
      funext j
      have hj : j.val < (w.extract 0 h).size := by simp [Nat.min_eq_left hw]
      have hz := (Array.findIdx?_eq_none_iff.mp find) _ (Array.getElem_mem hj)
      have he : w[j.val]! = [] := by
        simpa [Bool.not_eq_false', List.isEmpty_iff, getElem!_pos,
          lt_of_lt_of_le j.isLt hw] using hz
      simp [rowPrefix, he]
    have hs := mem.mpr zero
    refine ⟨rs, ?_, r, rr, ?_, by simp [hs]⟩
    · simp only [insertColumn, ← show w = rs.foldl (eliminate field) v from rfl,
        find, pure, Except.pure]
    · exact (sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hs)).symm
  | some i =>
    obtain ⟨bound,nonempty,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp find
    have hi : i < h := lt_of_lt_of_le bound Array.size_extract_le
    have iw := lt_of_lt_of_le hi hw
    have hn : w[i]! ≠ [] := by
      simpa [getElem!_pos, iw, List.isEmpty_iff] using nonempty
    obtain ⟨c, inv, rc, hc⟩ := inverse _ (by
      rw [getElem!_pos w i iw]
      exact rw' _ (Array.getElem_mem iw)) hn
    let p : Pivot := ⟨i,w.map ((field).mul c)⟩
    have hp : h ≤ p.row.size := by simpa [p] using hw
    have eq : vec p.row = val c • vec w := by
      funext j
      simp [p, rowPrefix, getElem!_pos, lt_of_lt_of_le j.isLt hw, ValueField.eval_mul]
    have hone : vec p.row ⟨i,hi⟩ = 1 := by rw [eq]; exact hc
    have hz (q : Pivot) (hq : q ∈ rs.toList) : vec p.row ⟨q.index,r.index _ hq⟩ = 0 := by
      rw [eq, Pi.smul_apply, smul_eq_mul,
        show vec w ⟨q.index, _⟩ = 0 from residual_zero_at rs r hv q hq, mul_zero]
    have hnon : vec v ∉ pivotSpan m h rs.toList := by
      intro e
      have h0 := congrFun (mem.mp e) ⟨i,hi⟩
      change val w[i]! = 0 at h0
      simp [h0] at hc
    let out := orderPivots (rs.map (clearPivot m p)) p
    refine ⟨out, ?_, reordered_reduced rs r p hp hi hone hz, ?_, ?_, ?_⟩
    · simp only [insertColumn, ← show w = rs.foldl (eliminate field) v from rfl,
        find, inv, bind, Except.bind, pure, Except.pure]
      rfl
    · have reduced : (field).ReducedColumn p.row := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := Array.mem_map.mp hx
        exact rc.mul pos (rw' _ hy)
      intro q hq
      rcases mem_order.mp (by simpa [out] using hq) with rfl | hm
      · exact reduced
      · obtain ⟨t,ht,rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hm)
        exact (rr _ ht).eliminate pos reduced
    · apply le_antisymm
      · apply (reordered_span_le rs r p hp hi _).mpr
        refine ⟨le_sup_left, ?_⟩
        rw [eq]
        apply Submodule.smul_mem
        have diff := le_sup_left (b := Submodule.span ℂ {vec v}) (residual_diff_mem rs r hv)
        have vin := le_sup_right (a := pivotSpan m h rs.toList)
          (Submodule.mem_span_singleton_self (vec v))
        simpa [w] using (pivotSpan m h rs.toList ⊔ Submodule.span ℂ {vec v}).sub_mem vin diff
      · obtain ⟨old, new⟩ := (reordered_span_le rs r p hp hi _).mp (le_refl _)
        refine sup_le old ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
        have nc : val c ≠ 0 := by intro hc'; simp [hc'] at hc
        have wmem := (pivotSpan m h out.toList).smul_mem (val c)⁻¹ new
        rw [eq, inv_smul_smul₀ nc] at wmem
        simpa [w] using (pivotSpan m h out.toList).add_mem (old (residual_diff_mem rs r hv)) wmem
    · simp [hnon, out, size_order]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
