module

public import Eisenstein.CuspBasis.CyclotomicTables

/-! # Packed verification of bivariate Fourier products

Pack the character polynomial at an integer base large enough to recover every
digit. The existing packed Fourier checker then verifies all q-degrees together.
Both bounds are checked in Lean, before reducing at the chosen root of unity.
-/

@[expose] public section
open WeightTwoCusps.EtaQuotient UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

abbrev Grid := List (List ℤ)

namespace Grid

def row (xs : Grid) (i : ℕ) := xs[i]?.getD []
def norm (xs : Grid) := (xs.map tableNorm).sum

private theorem row_norm (xs : Grid) (i : ℕ) : tableNorm (row xs i) ≤ norm xs := by
  induction xs generalizing i with
  | nil => simp [row, norm, tableNorm]
  | cons a xs ih =>
    cases i with
    | zero => simp [row, norm]
    | succ i => simpa [row, norm] using (ih i).trans (Nat.le_add_left (norm xs) (tableNorm a))

private def diagonal (xs ys : Grid) (n : ℕ) : ℕ → List ℤ
  | 0 => []
  | j+1 => addTables (diagonal xs ys n j) (multiplyTables (xs.row j) (ys.row (n-j)))

private theorem diagonal_norm (xs ys : Grid) (n j : ℕ) :
    tableNorm (diagonal xs ys n j) ≤ j * (norm xs * norm ys) := by
  induction j with
  | zero => simp [diagonal, tableNorm]
  | succ j ih =>
    rw [diagonal, Nat.succ_mul]
    exact (tableNorm_addTables ..).trans (Nat.add_le_add ih ((tableNorm_multiplyTables ..).trans
      (Nat.mul_le_mul (row_norm ..) (row_norm ..))))

private theorem diagonal_pack (base : ℤ) (xs ys : Grid) (n j : ℕ) :
    evaluateTable base (diagonal xs ys n j) = ∑ i ∈ Finset.range j,
      evaluateTable base (xs.row i) * evaluateTable base (ys.row (n-i)) := by
  induction j with
  | zero => simp [diagonal, evaluateTable]
  | succ j ih => rw [diagonal, evaluateTable_addTables, evaluateTable_multiplyTables, ih, Finset.sum_range_succ]

def base (p : ℕ) (xs ys zs : Grid) := p * (norm xs * norm ys) + norm zs + 1

def check (p : ℕ) (xs ys zs : Grid) : Bool :=
  let b := base p xs ys zs
  Tactic.packedProductCheck p (xs.map (evaluateTable b)) (ys.map (evaluateTable b))
    (zs.map (evaluateTable b))

private theorem read_pack (b : ℤ) (xs : Grid) (i : ℕ) :
    tableCoefficient (xs.map (evaluateTable b)) i = evaluateTable b (xs.row i) := by
  simp only [tableCoefficient, List.getElem?_map, row]
  cases xs[i]? <;> rfl

private def eval (z : ℂ) := GP.Coeffs.eval z

private theorem eval_add (z : ℂ) (a b : List ℤ) :
    eval z (addTables a b) = eval z a + eval z b := by
  induction a generalizing b with
  | nil => simp [addTables, eval, GP.Coeffs.eval_nil]
  | cons x a ih =>
    cases b with
    | nil => simp [addTables, eval, GP.Coeffs.eval_nil]
    | cons y b => change ((x+y : ℤ) : ℂ) + z * eval z (addTables a b) = _
                  rw [ih, Int.cast_add]
                  change _ = ((x : ℂ) + z * eval z a) + ((y : ℂ) + z * eval z b)
                  ring

private theorem eval_scale (z : ℂ) (s : ℤ) (a : List ℤ) :
    eval z (a.map (s * ·)) = s * eval z a := by
  induction a with
  | nil => simp [eval, GP.Coeffs.eval_nil]
  | cons x a ih =>
    change ((s*x : ℤ) : ℂ) + z * eval z _ = s * ((x : ℂ) + z * eval z a)
    rw [ih, Int.cast_mul]; ring

private theorem eval_mul (z : ℂ) (a b : List ℤ) :
    eval z (multiplyTables a b) = eval z a * eval z b := by
  induction a with
  | nil => simp [multiplyTables, eval, GP.Coeffs.eval_nil]
  | cons x a ih =>
    rw [multiplyTables, eval_add, eval_scale]
    change _ + ((0 : ℤ) + z * eval z (multiplyTables a b)) = ((x : ℂ) + z * eval z a) * _
    rw [ih]; push_cast; ring

private theorem eval_diagonal (z : ℂ) (xs ys : Grid) (n j : ℕ) :
    eval z (diagonal xs ys n j) =
      ∑ i ∈ Finset.range j, eval z (xs.row i) * eval z (ys.row (n-i)) := by
  induction j with
  | zero => simp [diagonal, eval, GP.Coeffs.eval_nil]
  | succ j ih => rw [diagonal, eval_add, eval_mul, ih, Finset.sum_range_succ]

private theorem eval_zero (z : ℂ) (a : List ℤ) (h : ∀ i < a.length, tableCoefficient a i = 0) :
    eval z a = 0 := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have hx := h 0 (by simp)
    change x = 0 at hx
    have ht := ih (fun i hi ↦ h (i+1) (by simpa using hi))
    change (x : ℂ) + z * eval z a = 0
    simp [ht, hx]

private theorem checked (z : ℂ) (xs ys zs : Grid) {p : ℕ} (ok : check p xs ys zs = true)
    (n : ℕ) (hn : n < p) :
    (∑ i ∈ Finset.range (n+1), eval z (xs.row i) * eval z (ys.row (n-i))) = eval z (zs.row n) := by
  let b := base p xs ys zs
  let a := diagonal xs ys n (n+1)
  let c := zs.row n
  let diff := addTables a (c.map (- ·))
  have h := Tactic.packedProductCheck_sound ok (⟨n,hn⟩ : Fin p)
  change convolution _ _ n = _ at h
  simp only [convolution, read_pack] at h
  have he : evaluateTable b a = evaluateTable b c := (diagonal_pack ..).trans h
  have hd : evaluateTable b diff = 0 := by simp [diff, evaluateTable_addTables, evaluateTable_neg, he]
  have hnorm : tableNorm diff < b := by
    apply lt_of_le_of_lt (tableNorm_addTables ..)
    rw [tableNorm_neg]
    exact (Nat.add_le_add ((diagonal_norm ..).trans (Nat.mul_le_mul_right _ hn)) (row_norm zs n)).trans_lt
      (Nat.lt_succ_self _)
  have hz := eval_zero z diff (fun i hi ↦ tableCoefficient_zero_of_evaluate_dvd
    (p := diff.length) hnorm (hd ▸ dvd_zero _) i hi)
  have hneg : c.map (- ·) = c.map ((-1 : ℤ) * ·) := by simp
  rw [← eval_diagonal]
  change eval z a = eval z c
  change eval z (addTables a (c.map (- ·))) = 0 at hz
  rw [hneg, eval_add, eval_scale] at hz
  push_cast at hz
  linear_combination hz

def unpackRows (d : ℕ) (xs : Grid) : List Poly :=
  xs.map (fun row ↦ row.map (fun a ↦ mkRat a d))

private theorem eval_unpack {m d : ℕ} [NeZero m] (hd : d ≠ 0) (xs : List ℤ) :
    cyclotomicValue m (xs.map fun a ↦ mkRat a d) =
      eval (ZMod.stdAddChar (1 : ZMod m)) xs / d := by
  induction xs with
  | nil => simp [eval, GP.Coeffs.eval_nil]
  | cons a xs ih =>
    simp only [List.map_cons, Poly.val_cons, ih, eval, GP.Coeffs.eval_cons,
      Rat.cast_mkRat_of_ne_zero _ (Nat.cast_ne_zero.mpr hd : (d : ℂ) ≠ 0)]
    ring

private theorem read_unpack {m d : ℕ} [NeZero m] (hd : d ≠ 0) (xs : Grid) (n : ℕ) :
    ((unpackRows d xs).map (cyclotomicValue m))[n]?.getD 0 =
      eval (ZMod.stdAddChar (1 : ZMod m)) (xs.row n) / d := by
  simp only [unpackRows, List.getElem?_map, row]
  cases xs[n]? <;> simp [eval_unpack hd, eval, GP.Coeffs.eval_nil]

/-- Two packed integer products verify the unreduced polynomial on each Fourier diagonal. -/
noncomputable def product {m p : ℕ} [NeZero m] {f g : ℍ → ℂ} (w : ℕ)
    (a : FourierTable m p f) (b : FourierTable m p g) (da db : ℕ) (xs ys zs : Grid)
    (ha : a.rows = unpackRows da xs) (hb : b.rows = unpackRows db ys) (hda : da ≠ 0) (hdb : db ≠ 0)
    (hl : zs.length = p) (ok : check p xs ys zs = true) : FourierTable m p (productColumn w 1 f g) where
  rows := unpackRows (da*db) zs
  analytic := analyticAt_cuspFunction_productColumn_one _ a.analytic b.analytic
  correct := by
    rw [productColumn_one, Tactic.first_coeffs_mul a.analytic b.analytic, a.correct, b.correct, ha, hb]
    apply List.ext_getElem
    · simp [Tactic.productWindow, unpackRows, hl]
    · intro i hi hi'
      have hlt : i < p := by simpa [Tactic.productWindow] using hi
      have hz : i < zs.length := hl ▸ hlt
      simp only [Tactic.productWindow, List.getElem_map, List.getElem_range, Nat.zero_add,
        Tactic.cauchyCoeff, read_unpack hda, read_unpack hdb, div_mul_div_comm, ← Finset.sum_div,
        checked _ xs ys zs ok i hlt]
      simp only [unpackRows, List.getElem_map, eval_unpack (Nat.mul_ne_zero hda hdb),
        Nat.cast_mul, row, List.getElem?_eq_getElem hz, Option.getD_some]

end Grid
end WeightTwoCusps.Eisenstein.CuspBasis
