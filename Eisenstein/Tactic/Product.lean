module

public import Eisenstein.ModularForm
public import WeightTwoCusps.EtaQuotient.QExpansion.PackedCertificates

/-! # Finite Cauchy products of period-one q-expansions -/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein.Tactic

open UpperHalfPlane
open WeightTwoCusps.EtaQuotient

abbrev AnalyticAtInfty (f : ℍ → ℂ) := AnalyticAt ℂ (cuspFunction 1 f) 0

theorem fun_square (f : ℍ → ℂ) : f ^ 2 = f * f := pow_two f

theorem fun_mul_apply (f g : ℍ → ℂ) : (fun z ↦ f z * g z) = f * g := rfl

theorem fun_square_apply (f : ℍ → ℂ) : (fun z ↦ f z ^ 2) = f * f := fun_square f

theorem analyticAtInfty_mul {f g : ℍ → ℂ} (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g) :
    AnalyticAtInfty (f * g) := by
  simpa only [AnalyticAtInfty, cuspFunction_mul hf.continuousAt hg.continuousAt] using hf.mul hg

private theorem analyticAtInfty_const (c : ℂ) : AnalyticAtInfty (fun _ ↦ c) := by
  have hc : cuspFunction 1 (fun _ ↦ c) = fun _ ↦ c := by
    ext q
    rcases eq_or_ne q 0 with rfl | hq
    · simpa [cuspFunction, Function.Periodic.cuspFunction] using! tendsto_const_nhds.limUnder_eq
    · simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq]
  unfold AnalyticAtInfty
  rw [hc]
  exact analyticAt_const

theorem analyticAtInfty_ofCharacter {N : ℕ} [NeZero N] (k : ℕ+) (χ : DirichletCharacter ℂ N)
    (hχ : χ (-1) = (-1 : ℂ) ^ (k : ℕ)) : AnalyticAtInfty (ofCharacter k χ hχ) :=
  analyticAt_cuspFunction_series ..

theorem analyticAtInfty_eisensteinSeries {N : ℕ} [NeZero N] (k : ℤ) (χ : DirichletCharacter ℂ N) :
    AnalyticAtInfty (eisensteinSeries k χ) := by
  cases k with
  | negSucc _ => exact analyticAtInfty_const 0
  | ofNat n =>
    cases n with
    | zero =>
      by_cases h : χ = 1
      · rw [eisensteinSeries, ite_eq_left h]
        exact analyticAtInfty_const 1
      · rw [eisensteinSeries, ite_eq_right h]
        exact analyticAtInfty_const 0
    | succ n =>
      by_cases h : χ (-1) = (-1 : ℂ) ^ (n + 1)
      · rw [eisensteinSeries, dite_eq_left h]
        exact analyticAtInfty_ofCharacter ⟨n + 1, Nat.succ_pos n⟩ χ h
      · rw [eisensteinSeries, dite_eq_right h]
        exact analyticAtInfty_const 0

theorem analyticAtInfty_E2 : AnalyticAtInfty _root_.EisensteinSeries.E2 :=
  analyticAt_cuspFunction_zero one_pos _root_.EisensteinSeries.E2_periodic
    E2_mdifferentiable _root_.EisensteinSeries.isBoundedAtImInfty_E2

/-- One Cauchy diagonal of two coefficient lists, with missing entries read as zero. -/
def cauchyCoeff (xs ys : List ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), xs[i]?.getD 0 * ys[n - i]?.getD 0

/-- The requested consecutive product coefficients, starting at `s`. -/
def productWindow (s len : ℕ) (xs ys : List ℂ) : List ℂ :=
  (List.range len).map fun j ↦ cauchyCoeff xs ys (s + j)

private theorem read_prefix {f : ℍ → ℂ} {i p : ℕ} (hi : i < p) :
    (first_coeffs p f)[i]?.getD 0 = (qExpansion 1 f).coeff i := by
  have h : i < (first_coeffs p f).length := by simpa using hi
  rw [List.getElem?_eq_getElem h, Option.getD_some]
  exact first_coeffs_getElem p f i h

theorem coeff_mul_prefix {f g : ℍ → ℂ} (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    {n p : ℕ} (hn : n < p) : (qExpansion 1 (f * g)).coeff n =
      cauchyCoeff (first_coeffs p f) (first_coeffs p g) n := by
  rw [UpperHalfPlane.qExpansion_mul hf hg, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, cauchyCoeff]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [read_prefix (by omega : i < p), read_prefix (by omega : n - i < p)]

theorem coeff_mul_window {f g : ℍ → ℂ} (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    (n : ℕ) : (qExpansion 1 (f * g)).coeff n =
      (productWindow n 1 (first_coeffs (n + 1) f) (first_coeffs (n + 1) g)).headD 0 := by
  simpa [productWindow] using coeff_mul_prefix hf hg (Nat.lt_succ_self n)

theorem first_coeffs_mul {f g : ℍ → ℂ} (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    (p : ℕ) : first_coeffs p (f * g) = productWindow 0 p (first_coeffs p f) (first_coeffs p g) := by
  rw [first_coeffs_eq_map_range, productWindow]
  exact List.map_congr_left fun j hj ↦ by
    simpa only [Nat.zero_add] using coeff_mul_prefix hf hg (List.mem_range.mp hj)

theorem map_coeffs_mul {f g : ℍ → ℂ} (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    (s len : ℕ) :
    (List.range len).map (fun j ↦ (qExpansion 1 (f * g)).coeff (s + j)) =
      productWindow s len (first_coeffs (s + len) f) (first_coeffs (s + len) g) :=
  List.map_congr_left fun _ hj ↦
    coeff_mul_prefix hf hg (Nat.add_lt_add_left (List.mem_range.mp hj) s)

/-- A shared denominator for an entire rational factor allows one integer product certificate. -/
def unpack (d : ℕ) (z : ℤ) : ℂ := (mkRat z d : ℚ)

theorem eq_unpack_of_isRat {x : ℂ} {d : ℕ} {z : ℤ}
    (h : Mathlib.Meta.NormNum.IsRat x (mkRat z d).num (mkRat z d).den) : x = unpack d z := by
  rw [unpack, Rat.cast_def]
  exact h.to_raw_eq

theorem cons_unpack {x : ℂ} {d : ℕ} {z : ℤ} {xs : List ℂ} {zs : List ℤ}
    (hx : x = unpack d z) (ht : xs = zs.map (unpack d)) :
    x :: xs = (z :: zs).map (unpack d) := congrArg₂ List.cons hx ht

private theorem unpack_eq {d : ℕ} (hd : d ≠ 0) (z : ℤ) : unpack d z = (z : ℂ) / d :=
  Rat.cast_mkRat_of_ne_zero _ (Nat.cast_ne_zero.mpr hd)

private theorem read_unpack {d : ℕ} (hd : d ≠ 0) (xs : List ℤ) (i : ℕ) :
    (xs.map (unpack d))[i]?.getD 0 = (tableCoefficient xs i : ℂ) / d := by
  simp only [List.getElem?_map, tableCoefficient]
  cases xs[i]? <;> simp [unpack_eq hd]

private theorem cauchyCoeff_unpack {da db : ℕ} (ha : da ≠ 0) (hb : db ≠ 0)
    (xs ys : List ℤ) (n : ℕ) :
    cauchyCoeff (xs.map (unpack da)) (ys.map (unpack db)) n =
      unpack (da * db) (convolution (tableCoefficient xs) (tableCoefficient ys) n) := by
  simp only [cauchyCoeff, read_unpack ha, read_unpack hb, unpack_eq (Nat.mul_ne_zero ha hb),
    convolution, Int.cast_sum, Int.cast_mul, Nat.cast_mul, div_mul_div_comm, Finset.sum_div]

theorem productWindow_of_table {s len da db : ℕ} {xs ys zs : List ℤ}
    (ha : da ≠ 0) (hb : db ≠ 0) (hz : zs.length = len)
    (h : ∀ j : Fin len, convolution (tableCoefficient xs) (tableCoefficient ys) (s + j) =
      tableCoefficient zs j) :
    productWindow s len (xs.map (unpack da)) (ys.map (unpack db)) = zs.map (unpack (da * db)) := by
  apply List.ext_getElem
  · simp [productWindow, hz]
  · intro i hi hi'
    have hlen : i < len := by simpa [productWindow] using hi
    have hzs : i < zs.length := hz ▸ hlen
    simp only [productWindow, List.getElem_map, List.getElem_range, cauchyCoeff_unpack ha hb,
      h ⟨i, hlen⟩, tableCoefficient, List.getElem?_eq_getElem hzs, Option.getD_some]

theorem productWindow_packed {len da db : ℕ} {xs ys zs : List ℤ}
    (ha : da ≠ 0) (hb : db ≠ 0) (hz : zs.length = len)
    (h : IsCoefficientTable (convolution (tableCoefficient xs) (tableCoefficient ys)) len zs) :
    productWindow 0 len (xs.map (unpack da)) (ys.map (unpack db)) = zs.map (unpack (da * db)) :=
  productWindow_of_table ha hb hz (fun j ↦ by simpa only [Nat.zero_add] using h j)

/-- Read the left table once, pairing it with the right table in descending order. -/
def dotAt (b : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a * b 0
  | a :: as, n + 1 => a * b (n + 1) + dotAt b as n

theorem dotAt_eq (b : ℕ → ℤ) (xs : List ℤ) (n : ℕ) :
    dotAt b xs n = convolution (tableCoefficient xs) b n := by
  induction xs generalizing n with
  | nil => simp [dotAt, convolution, tableCoefficient]
  | cons x xs ih =>
    cases n with
    | zero => simp [dotAt, convolution, tableCoefficient]
    | succ n =>
      rw [dotAt, ih]
      conv_rhs => rw [convolution, Finset.sum_range_succ']
      simp only [convolution, tableCoefficient, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, Nat.add_sub_add_right, Nat.sub_zero]
      exact add_comm _ _

/-- Check a window with direct array lookups, including an isolated high degree. -/
def diagonalCheck (s len : ℕ) (xs ys zs : List ℤ) : Bool :=
  let right := ys.toArray
  checkCoefficientPrefix (dotAt (fun i ↦ right[i]?.getD 0) xs) s len zs

theorem productWindow_checked {s len da db : ℕ} {xs ys zs : List ℤ}
    (ha : da ≠ 0) (hb : db ≠ 0) (hz : zs.length = len)
    (h : diagonalCheck s len xs ys zs = true) :
    productWindow s len (xs.map (unpack da)) (ys.map (unpack db)) = zs.map (unpack (da * db)) := by
  have hy : (fun i ↦ ys.toArray[i]?.getD 0) = tableCoefficient ys := by
    funext i
    simp [tableCoefficient]
  change checkCoefficientPrefix (dotAt (fun i ↦ ys.toArray[i]?.getD 0) xs) s len zs = true at h
  rw [hy] at h
  exact productWindow_of_table ha hb hz fun j ↦
    (dotAt_eq _ _ _).symm.trans (checkCoefficientPrefix_sound h _ j.isLt)

/-- Check every degree below `len` with one big-integer multiplication. -/
def packedProductCheck (len : ℕ) (xs ys zs : List ℤ) : Bool :=
  let base := tableNorm xs * tableNorm ys + tableNorm zs + 1
  decide ((base : ℤ) ^ len ∣ evaluateTable base xs * evaluateTable base ys - evaluateTable base zs)

theorem packedProductCheck_sound {len : ℕ} {xs ys zs : List ℤ}
    (h : packedProductCheck len xs ys zs = true) :
    IsCoefficientTable (convolution (tableCoefficient xs) (tableCoefficient ys)) len zs :=
  convolution_table_packed (Nat.lt_succ_self _) (of_decide_eq_true h)

end WeightTwoCusps.Eisenstein.Tactic
