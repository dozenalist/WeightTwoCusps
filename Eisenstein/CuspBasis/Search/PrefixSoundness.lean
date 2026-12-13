module

public import Eisenstein.CuspBasis.Search.SolveSemantics
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.CuspBasis.Search.Sparse
import Mathlib.Algebra.BigOperators.Fin

/-! # The equations solved by the search imply cuspidality and the identity pivot minor -/

public noncomputable section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {m : ℕ} [NeZero m]
local notation "val" => cyclotomicValue m
local notation "field" => ValueField.ofOrder m

private theorem residual_spec {h : ℕ} {S : Submodule ℂ (Fin h → ℂ)} (v : Column)
    (hv : v.size = h) (ts : Echelon) (ht : ∀ r ∈ ts, RowIn m h S r.row) :
    let w := residual field ts v
    w.size = h ∧ (fun i : Fin h => val v[i.val]! - val w[i.val]!) ∈ S := by
  dsimp only [residual]
  apply Array.foldl_induction (fun _ (w : Column) => w.size = h ∧
    (fun i : Fin h => val v[i.val]! - val w[i.val]!) ∈ S) (by
      exact ⟨hv, by simp only [sub_self]; exact S.zero_mem⟩)
  intro j w hw
  let p := ts[j]
  obtain ⟨hp, hr⟩ := ht p (Array.getElem_mem j.isLt)
  let a := Poly.scale (-1) w[p.index]!
  let step := if a.isEmpty then w else w.zipWith (fun x y => addVal x ((field).mul a y)) p.row
  change step.size = h ∧ (fun i : Fin h => val v[i.val]! - val step[i.val]!) ∈ S
  dsimp only [step]
  split
  · exact hw
  · obtain ⟨len, hs⟩ := hw
    refine ⟨by simp [len, hp], ?_⟩
    convert S.sub_mem hs (S.smul_mem (val (Poly.scale (-1) w[p.index]!)) hr) using 1
    ext i
    simp [getElem!_pos, len, hp, i.isLt, eval_addVal, ValueField.eval_mul]
    ring

private theorem sparseCoordinates_value {V : Type*} [AddCommGroup V] [Module ℂ V]
    (terms : Array ProductColumn) (F : ProductColumn → V) (v : Column) :
    sparseValue m terms F (sparseCoordinates terms.size v) =
      ∑ t : Fin terms.size, val v[t.val]! • F terms[t] := by
  let term (i : Fin terms.size) : Option (ℕ × Poly) :=
    if v[i.val]!.isEmpty then none else some (i.val+1, v[i.val]!)
  have comp (is : List (Fin terms.size)) :
      ((is.filterMap term).map (fun t => val t.2 • readProduct terms F t.1)).sum =
        (is.map fun i => val v[i.val]! • F terms[i]).sum := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      by_cases e : v[i.val]! = []
      · have t : term i = none := by simp [term, e]
        simp only [List.filterMap_cons, t, List.map_cons, List.sum_cons, e, Poly.val_nil,
          zero_smul, zero_add, ih]
      · have t : term i = some (i.val+1, v[i.val]!) := by simp [term, e]
        simp only [List.filterMap_cons, t, List.map_cons, List.sum_cons, ih]
        congr 2
        simp [readProduct]
  rw [sparseValue, sparseCoordinates, List.toList_toArray]
  exact (comp _).trans (by rw [← List.ofFn_eq_map, List.sum_ofFn])

theorem PrefixCertificate.sound {tables k p last terms xs ps}
    (cert : PrefixCertificate (.ofOrder m tables) k p last terms xs ps)
    {S : Submodule ℂ (Fin (last + 1) → ℂ)}
    (src : ∀ v, DifferenceSource (.ofOrder m tables) k p last terms v → RowIn m (last + 1) S v)
    (j : Fin xs.size) :
    let cols := terms.map (fun c => columnReference (.ofOrder m tables) c last 1)
    let v := coordinatePrefix field (last + 1) cols xs[j]
    RowIn m (last + 1) S v ∧ ∀ i : Fin xs.size, ps[i.val]! ≤ last ∧
      val v[ps[i.val]!]! = if i = j then 1 else 0 := by
  intro cols v
  obtain ⟨ts, ht, ep, hd, rs, hr, solutions⟩ := cert
  let h := last+1
  let d := ps.size
  have hdim : xs.size = d := by simp [d, ep, pivotDegrees, hd]
  have valid (r) (mem : r ∈ ts) := (ht r mem).rowIn src
  let col (c) := columnReference (.ofOrder m tables) c last 1
  let rem (c) := residual field ts (col c)
  let eqs := cols.map (conditionColumn field ts ps)
  have hcount : eqs.size = terms.size := by simp [eqs, cols]
  have proj (c) : (rem c).size = h ∧
      (fun i : Fin h => val (col c)[i.val]! - val (rem c)[i.val]!) ∈ S :=
    residual_spec _ (columnReference_size ..) _ valid
  obtain ⟨z, run, sparse⟩ := solutions j
  have sizes : ∀ c ∈ eqs, c.size = h+d := by
    intro c hc
    obtain ⟨t, ht', rfl⟩ := Array.mem_map.mp hc
    obtain ⟨c, _, rfl⟩ := Array.mem_map.mp ht'
    simp only [conditionColumn, Array.size_append, Array.size_map]
    exact congrArg (· + d) (proj c).1
  change solveColumn field rs terms.size (pivotTarget h d j.val) = some z at run
  have solve := solveColumn_sound (m := m) sizes (target := pivotTarget h d j.val)
    (by simp [pivotTarget]) hr (by rw [hcount]; exact run)
  have equation (i : Fin (h+d)) : val (pivotTarget h d j.val)[i.val]! =
      ∑ t : Fin terms.size, val z[t.val]! *
        val (conditionColumn field ts ps (col terms[t]))[i.val]! := by
    refine (solve.2 i).trans (Fintype.sum_equiv (finCongr hcount) _ _ ?_)
    intro t
    simp [eqs, cols, col, Fin.getElem_fin, finCongr]
  let F (c : ProductColumn) (i : Fin h) := val (col c)[i.val]!
  have e := coordinatePrefix_spec (m := m) terms col F (LinearMap.id (R := ℂ))
    (by intros; apply columnReference_size) (by intros; rfl) xs[j]
  have expansion (i : Fin h) : val v[i.val]! = ∑ t : Fin terms.size,
      val z[t.val]! * val (col terms[t])[i.val]! := by
    calc
      _ = (sparseValue m terms F xs[j]) i := e.2 i
      _ = _ := by rw [sparse, sparseCoordinates_value, Finset.sum_apply]; rfl
  have low (c) (i : Fin h) : val (conditionColumn field ts ps (col c))[i.val]! =
      val (rem c)[i.val]! := by
    change val (rem c ++ ps.map _)[i.val]! = _
    simp [getElem!_pos, (proj c).1, i.isLt, show i.val < h + ps.size by omega]
  have high (c) (i : Fin d) : val (conditionColumn field ts ps (col c))[h+i.val]! =
      val (col c)[ps[i.val]!]! := by
    change val (rem c ++ ps.map _)[h+i.val]! = _
    have hib : i.val < ps.size := i.isLt
    simp [getElem!_pos, (proj c).1, hib, Array.getElem_append_right]
  have null (i : Fin h) :
      (∑ t : Fin terms.size, val z[t.val]! * val (rem terms[t])[i.val]!) = 0 := by
    have hi := equation ⟨i.val, by omega⟩
    symm
    have zero : val (pivotTarget h d j.val)[i.val]! = 0 := by
      simp [pivotTarget, getElem!_pos, i.isLt, show i.val < h+d by omega]
    simpa only [low _ i, zero] using hi
  refine ⟨⟨e.1, ?_⟩, ?_⟩
  · have mem := S.sum_mem (t := Finset.univ) fun (t : Fin terms.size) _ =>
      S.smul_mem (val z[t.val]!) (proj terms[t]).2
    convert mem using 1
    ext i
    simp only [expansion, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, null i, sub_zero]
  · intro i
    have hi : i.val < d := by omega
    have hj : j.val < d := by omega
    have bound : ps[i.val]! ≤ last := by
      rw [ep, pivotDegrees]
      have hts : i.val < ts.size := by omega
      simp [getElem!_pos, hts]
    refine ⟨bound, ?_⟩
    let u : Fin h := ⟨ps[i.val]!, by dsimp [h]; omega⟩
    rw [show val v[ps[i.val]!]! = _ from expansion u]
    have hi' := equation ⟨h + i.val, by omega⟩
    symm
    have hiFin : i.val < d := hi
    simp only [high _ (⟨i.val, hiFin⟩ : Fin d)] at hi'
    simpa [pivotTarget, getElem!_pos, hi, hj,
      u, Array.getElem_append_right, Array.getElem_setIfInBounds,
      Fin.ext_iff, apply_ite, eq_comm] using hi'

end WeightTwoCusps.Eisenstein.CuspBasis.Search
