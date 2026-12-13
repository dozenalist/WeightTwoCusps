module

import all Init.Data.Array.QSort.Basic
import Mathlib.Tactic.SplitIfs

/-! # Row membership through the executable's in-place quicksort -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private abbrev AllEntries {α : Type*} {n : Nat} (P : α → Prop) (v : Vector α n) :=
  ∀ i (hi : i < n), P v[i]

private theorem AllEntries.swap {α : Type*} {n : Nat} {P : α → Prop} {v : Vector α n}
    (hv : AllEntries P v) {i j : Nat} (hi hj) : AllEntries P (v.swap i j hi hj) := by
  intro k hk
  rw [Vector.getElem_swap]
  split_ifs <;> apply hv

private theorem partitionLoop_preserves {α : Type*} {n : Nat} (P : α → Prop) (lt : α → α → Bool)
    (lo hi : Nat) (hhi : hi < n) (pivot : α) (v : Vector α n) (i k : Nat) (ilo ik w) :
    AllEntries P v → AllEntries P (Array.qpartition.loop lt lo hi hhi pivot v i k ilo ik w).2 := by
  fun_induction Array.qpartition.loop lt lo hi hhi pivot v i k ilo ik w with
  | case1 v i k _ _ _ h e ih =>
    exact fun hv ↦ ih (hv.swap _ _)
  | case2 v i k _ _ _ h e ih =>
    exact ih
  | case3 v i k _ _ _ h =>
    exact fun hv ↦ hv.swap (by omega) hhi

private theorem partition_preserves {α : Type*} {n : Nat} (P : α → Prop) (lt : α → α → Bool)
    (v : Vector α n) (lo hi : Nat) (w hlo hhi) (hv : AllEntries P v) :
    AllEntries P (Array.qpartition v lt lo hi w hlo hhi).2 := by
  unfold Array.qpartition
  apply partitionLoop_preserves
  have step (as : Vector α n) (i j : Nat) (hi hj) (q : Prop) [Decidable q] (h : AllEntries P as) :
      AllEntries P (if q then as.swap i j hi hj else as) := by
    split
    · exact h.swap hi hj
    · exact h
  exact step _ _ _ _ _ _ (step _ _ _ _ _ _ (step _ _ _ _ _ _ hv))

private theorem sort_preserves {α : Type*} {n : Nat} (P : α → Prop) (lt : α → α → Bool)
    (v : Vector α n) (lo hi : Nat) (w hlo hhi) :
    AllEntries P v → AllEntries P (Array.qsort.sort lt v lo hi w hlo hhi) := by
  fun_induction Array.qsort.sort lt v lo hi w hlo hhi with
  | case1 v lo hi w hlo hhi h mid hm v' eq ge =>
    simpa only [eq] using partition_preserves P lt v lo hi w hlo hhi
  | case2 v lo hi w hlo hhi h mid hm v' eq ge ih _ ih' =>
    intro hv
    exact ih' (ih (by simpa only [eq] using partition_preserves P lt v lo hi w hlo hhi hv))
  | case3 v lo hi w hlo hhi h =>
    exact id

theorem qsort_preserves {α : Type*} (P : α → Prop) (v : Array α) (lt : α → α → Bool)
    (hv : ∀ a ∈ v, P a) : ∀ a ∈ v.qsort lt, P a := by
  unfold Array.qsort
  split
  · exact hv
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ha
    rw [Vector.getElem_toArray]
    apply sort_preserves
    exact fun j hj ↦ hv _ (Array.getElem_mem hj)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
