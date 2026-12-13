module

public import Eisenstein.CuspBasis.Search.Sieve
import Eisenstein.CuspBasis.Search.ConvolutionSemantics
public import Eisenstein.FactorFourier
import all Eisenstein.CuspBasis.Search.Fourier
import all Init.Data.Nat.Fold

/-! # The Fourier coefficients read by the native product and Hecke routines -/

public noncomputable section

open UpperHalfPlane DirichletCharacter

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {m : ℕ} [NeZero m]
local notation "val" => cyclotomicValue m

private theorem ordinary_dilate {u v : ℕ} [NeZero u] [NeZero v] (k t : ℕ+)
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u) (n : ℕ) :
    (if (t : ℕ) ∣ n then fourierCoeff k β α 1 (n / t) else 0) = fourierCoeff k β α t n := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hd : (t : ℕ) ∣ n
  · have hq := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) t.pos
    simp [fourierCoeff, hn, hd, hq.ne']
  · simp [fourierCoeff, hn, hd]

private theorem weightTwo_base (α β : DirichletCharacter ℂ 1) (n : ℕ) :
    fourierCoeff 2 β α 1 n =
      if n = 0 then -1/24 else (ArithmeticFunction.sigma 1 n : ℂ) := by
  by_cases e : n = 0
  · subst n
    norm_num [constantTerm, generalizedBernoulli_modOne, bernoulli', bernoulli_two, eq_ratCast]
  · simp [fourierCoeff, e, twistedDivisorSum_modOne_eq_sigma]

/-- The weight-zero factor has the Fourier coefficients of the constant one. -/
theorem factorReference_zero_weight (tables : Tables) (f : Factor) (hw : f.weight = 0)
    (last n : ℕ) (hn : n ≤ last) :
    val (factorReference (.ofOrder m tables) f last)[n]! = if n = 0 then 1 else 0 := by
  have lt' : n < last + 1 := by omega
  by_cases h : n = 0 <;>
    simp [factorReference, hw, indexWindow_eq, getElem!_pos, lt', Array.getElem_range, h]

/-- Both dilation branches, including the exceptional weight-two correction, read from the
same Bernoulli constant and twisted divisor sums as the analytic factors. -/
theorem factorReference_spec (tables : Tables) (f : Factor) (k t : ℕ+)
    (hw : f.weight = k) (ht : f.dilation = t)
    (a b : CharData) [NeZero a.level] [NeZero b.level]
    (ha : charData m tables[f.alpha]! = a) (hb : charData m tables[f.beta]! = b)
    (corr : (f.weight = 2 ∧ f.alpha = (1, 1) ∧ f.beta = (1, 1)) ↔
      (k.val = 2 ∧ a.level = 1 ∧ b.level = 1))
    (α : DirichletCharacter ℂ a.level) (β : DirichletCharacter ℂ b.level)
    (hα : ∀ n : ℕ, α n = val (a.value n)) (hβ : ∀ n : ℕ, β n = val (b.value n))
    (last n : ℕ) (hn : n ≤ last) :
    val (factorReference (.ofOrder m tables) f last)[n]! =
      productFactorCoefficient k α β t n := by
  have base (l i : ℕ) (hi : i ≤ l) :
      val (baseCoeffs (.ofOrder m tables) {f with dilation := 1} l)[i]! =
        fourierCoeff k β α 1 i := by
    rw [baseCoeffs_spec _ _ _ _ hi]
    simpa only [ha, hb, hw, PNat.val_ofNat] using
      (fourierCoeff_eq_factorPoly a b k 1 α β hα hβ i).symm
  have lt' : n < last + 1 := by omega
  have pos : f.weight ≠ 0 := hw ▸ k.pos.ne'
  simp only [factorReference, ite_eq_right pos, baseRequest, dilateCoeffs, indexWindow_eq,
    getElem!_pos, Array.size_map, Array.size_range, lt', Array.getElem_map,
    Array.getElem_range, corrected, Bool.and_eq_true,
    beq_iff_eq, and_assoc, corr, ht, ← Nat.dvd_iff_mod_eq_zero]
  unfold productFactorCoefficient
  by_cases e : k.val = 2 ∧ a.level = 1 ∧ b.level = 1
  · obtain ⟨hk, ea, eb⟩ := e
    obtain rfl : k = 2 := Subtype.ext hk
    cases a with | mk an ast ax =>
      cases b with | mk bn bst bx =>
        change an = 1 at ea
        change bn = 1 at eb
        subst an bn
        simp only [PNat.val_ofNat, and_self, ite_true, eval_addVal, Poly.val_scale, Rat.cast_neg,
          Rat.cast_natCast, base _ _ hn, weightTwo_base]
        by_cases d : (t : ℕ) ∣ n
        · rw [ite_eq_left d, base _ _ ((Nat.div_le_self ..).trans hn), weightTwo_base]
          by_cases z : n = 0
          · simp [z]; ring
          · have hq := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero z) d) t.pos
            simp [z, hq.ne', d]; ring
        · have z : n ≠ 0 := fun hn ↦ d (hn ▸ dvd_zero _)
          simp [d, z]
  · simp only [e, ite_false]
    rw [← ordinary_dilate]
    by_cases d : (t : ℕ) ∣ n
    · simp only [d, ite_true]
      exact base _ _ (Nat.div_le_div_right hn)
    · simp [d]

def heckeValue (w p : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if p = 1 then a n else a (p*n) + if p ∣ n then (p : ℂ) ^ (w-1) * a (n/p) else 0

private theorem heckeCoeff_spec (w p : ℕ) (a : ℕ → Poly) (n : ℕ) :
    val (heckeCoeff w p a n) = heckeValue w p (fun i ↦ val (a i)) n := by
  by_cases hp : p = 1 <;> by_cases hd : p ∣ n <;>
    simp [heckeCoeff, heckeValue, hp, hd, ← Nat.dvd_iff_mod_eq_zero, eval_addVal, Poly.val_scale]

private theorem heckeValue_congr (w : ℕ) (p : ℕ+) (n : ℕ) {a b : ℕ → ℂ}
    (h : ∀ i ≤ (p : ℕ) * n, a i = b i) : heckeValue w p a n = heckeValue w p b n := by
  have hn : n ≤ (p : ℕ) * n := Nat.le_mul_of_pos_left n p.pos
  simp only [heckeValue]
  rw [h n hn, h _ le_rfl, h _ ((Nat.div_le_self ..).trans hn)]

theorem columnReference_spec (tables : Tables) (c : ProductColumn) (q p : ℕ+)
    (hp : c.prime = p) (last n : ℕ) (hn : n ≤ last) (a b : ℕ → ℂ)
    (left : ∀ l i, i ≤ l → val (factorReference (.ofOrder m tables) c.factors.left l)[i]! = a i)
    (right : ∀ l i, i ≤ l → val (factorReference (.ofOrder m tables) c.factors.right l)[i]! = b i) :
    let w := c.factors.left.weight + c.factors.right.weight
    val (columnReference (.ofOrder m tables) c last q)[n]! =
      heckeValue w q (heckeValue w p (fun j ↦ ∑ i ∈ Finset.range (j+1), a i * b (j-i))) n := by
  intro w
  have hi : n < last + 1 := by omega
  simp only [columnReference, heckeWindow, indexWindow_eq, getElem!_pos, hi, Array.size_map,
    Array.size_range, Array.getElem_map, Array.getElem_range, hp, heckeCoeff_spec]
  apply heckeValue_congr
  intro j hj
  apply heckeValue_congr
  intro u hu
  rw [show (FourierContext.ofOrder m tables).field = .ofOrder m from rfl, productDiagonal_spec]
  have bound : u ≤ (q : ℕ) * (p : ℕ) * last := calc
    u ≤ (p : ℕ) * j := hu
    _ ≤ (p : ℕ) * ((q : ℕ)*n) := Nat.mul_le_mul_left _ hj
    _ ≤ (q : ℕ) * (p : ℕ) * last := by rw [← Nat.mul_assoc, Nat.mul_comm (p : ℕ)]; gcongr
  apply Finset.sum_congr rfl
  intro i hmem
  have hle : i ≤ u := Nat.le_of_lt_succ (Finset.mem_range.mp hmem)
  rw [left _ _ (hle.trans bound), right _ _ ((Nat.sub_le ..).trans bound)]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
