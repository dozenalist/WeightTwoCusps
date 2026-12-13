module

public import Eisenstein.CuspBasis.Search.Certificate
public import Eisenstein.CuspBasis.Search.RowSpace

/-! # Complex interpretation of the returned one-based sparse columns -/

public noncomputable section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {m h : ℕ} [NeZero m] {V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "val" => cyclotomicValue m

theorem Generated.rowIn {height A v} (hv : Generated (.ofOrder m) height A v)
    {S : Submodule ℂ (Fin h → ℂ)} (src : ∀ v, A v → RowIn m h S v) : RowIn m h S v := by
  induction hv with
  | input hs => exact src _ hs
  | insert _ _ ok r hr iv ir => exact RowIn.insert height iv ir ok r hr

def sparseValue (m : ℕ) [NeZero m] (terms : Array ProductColumn) (F : ProductColumn → V)
    (xs : Coordinates) : V :=
  (xs.toList.map fun t ↦ cyclotomicValue m t.2 • readProduct terms F t.1).sum

theorem coordinatePrefix_spec (terms : Array ProductColumn) (cols : ProductColumn → Column)
    (F : ProductColumn → V) (L : V →ₗ[ℂ] (Fin h → ℂ))
    (hs : ∀ c ∈ terms, (cols c).size = h)
    (hc : ∀ c ∈ terms, ∀ i : Fin h, val (cols c)[i.val]! = L (F c) i)
    (xs : Coordinates) :
    let v := coordinatePrefix (.ofOrder m) h (terms.map cols) xs
    v.size = h ∧ ∀ i : Fin h, val v[i.val]! = L (sparseValue m terms F xs) i := by
  simp only [coordinatePrefix, sparseValue, ← Array.foldr_toList]
  induction xs.toList with
  | nil => simp [getElem!_pos]
  | cons t ts ih =>
    obtain ⟨a, s⟩ := t
    let v := ts.foldr (fun term acc ↦ addTerm (.ofOrder m) (terms.map cols) acc term)
      (Array.replicate h [])
    let u := (ts.map fun t ↦ val t.2 • readProduct terms F t.1).sum
    obtain ⟨hv, hi⟩ := ih
    change v.size = h at hv
    change ∀ i : Fin h, val v[i.val]! = L u i at hi
    change (addTerm (.ofOrder m) (terms.map cols) v (a,s)).size = h ∧ ∀ i : Fin h,
      val (addTerm (.ofOrder m) (terms.map cols) v (a,s))[i.val]! =
        L (val s • readProduct terms F a + u) i
    cases a with
    | zero => simpa [addTerm, readProduct] using And.intro hv hi
    | succ a =>
      by_cases ha : a < terms.size
      · let c := terms[a]
        have mem : c ∈ terms := Array.getElem_mem ha
        have hc' := hc c mem
        have hsize := hs c mem
        simp only [addTerm, Array.getElem?_map, getElem?_pos terms a ha, Option.map_some,
          readProduct, Option.getD_some, map_add, map_smul]
        refine ⟨by simp [hv, show (cols terms[a]).size = h from hsize], ?_⟩
        intro i
        have h1 : i.val < v.size := hv.symm ▸ i.isLt
        have h2 : i.val < (cols c).size := hsize.symm ▸ i.isLt
        have ev := hi i
        have ec := hc' i
        rw [getElem!_pos v i.val h1] at ev
        rw [getElem!_pos (cols c) i.val h2] at ec
        change val (v.zipWith _ (cols c))[i.val]! = val s * L (F c) i + L u i
        rw [getElem!_pos _ _ (by simp [h1, h2]), Array.getElem_zipWith, eval_addVal,
          ValueField.eval_mul, ev, ec, add_comm]
      · simpa [addTerm, readProduct, getElem?_neg terms a ha] using And.intro hv hi

theorem sparseValue_coe {N k : ℕ} {χ : DirichletCharacter ℂ N} (terms : Array ProductColumn)
    (F : ProductColumn → modFormCharSpace (k : ℤ) χ.toUnitHom)
    (f : ProductColumn → UpperHalfPlane → ℂ)
    (hf : ∀ c ∈ terms, ((F c).val : UpperHalfPlane → ℂ) = f c) (xs : Coordinates) :
    ((sparseValue m terms F xs).val : UpperHalfPlane → ℂ) =
      productCombination (xs.toList.map fun t ↦ (val t.2, readProduct terms f t.1)) := by
  have read (a : ℕ) :
      ((readProduct terms F a).val : UpperHalfPlane → ℂ) = readProduct terms f a := by
    cases a with
    | zero => rfl
    | succ a =>
      by_cases ha : a < terms.size
      · simp only [readProduct, getElem?_pos terms a ha, Option.map_some, Option.getD_some]
        exact hf _ (Array.getElem_mem ha)
      · simp only [readProduct, getElem?_neg terms a ha, Option.map_none, Option.getD_none]
        rfl
  simp only [sparseValue, productCombination, List.map_map, Function.comp_def]
  induction xs.toList with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Submodule.coe_add, Submodule.coe_smul_of_tower,
      FunLike.coe_add, FunLike.coe_smul, read, ih]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
