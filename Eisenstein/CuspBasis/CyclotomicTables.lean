module

public import Eisenstein.CuspBasis.CyclotomicPrefix

/-! # Checking coefficient tables of cyclotomic Eisenstein products -/

@[expose] public noncomputable section

open UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

variable {m : ℕ} [NeZero m]
local notation "val" => cyclotomicValue m

private theorem eval_ints (a : List ℤ) :
    val (a.map Int.cast) = GP.Coeffs.eval (ZMod.stdAddChar (1 : ZMod m)) a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih, GP.Coeffs.eval_cons]

theorem checkedRoot (a : List ℤ) (num den : List ℕ)
    (hd : ∀ d ∈ den, d ≠ 0 ∧ d < m)
    (hc : GP.Coeffs.trim (GP.Coeffs.mul (a.map Neg.neg ++ [1]) (GP.Coeffs.factorProduct den)) =
      GP.Coeffs.trim (GP.Coeffs.factorProduct (m :: num))) :
    ZMod.stdAddChar (1 : ZMod m) ^ (a.map (Int.cast : ℤ → ℚ)).length = val (a.map Int.cast) := by
  have h := GP.Coeffs.root_relation m _ num den hd hc
  have hp (xs : List ℤ) :
      GP.Coeffs.eval (ZMod.stdAddChar (1 : ZMod m)) (xs.map Neg.neg ++ [1]) =
        ZMod.stdAddChar (1 : ZMod m)^xs.length - GP.Coeffs.eval (ZMod.stdAddChar (1 : ZMod m)) xs := by
    induction xs with
    | nil => simp [GP.Coeffs.eval_cons, GP.Coeffs.eval_nil]
    | cons x xs ih =>
      simp only [List.map_cons, List.cons_append, List.length_cons, GP.Coeffs.eval_cons,
        Int.cast_neg, ih, pow_succ]; ring
  rwa [hp, sub_eq_zero, ← eval_ints, ← List.length_map (f := (Int.cast : ℤ → ℚ))] at h

/-- The rows are rational polynomials, interpreted at the one specified root. -/
structure FourierTable (m p : ℕ) [NeZero m] (f : ℍ → ℂ) where
  rows : List Poly
  analytic : Tactic.AnalyticAtInfty f
  correct : first_coeffs p f = rows.map (cyclotomicValue m)

namespace FourierTable
variable {p : ℕ} {f g : ℍ → ℂ}

def factor (a b : CharData) [NeZero a.level] [NeZero b.level]
    (k t : ℕ+) (α : DirichletCharacter ℂ a.level) (β : DirichletCharacter ℂ b.level)
    (ha : ∀ n : ℕ, α n = val (a.value n)) (hb : ∀ n : ℕ, β n = val (b.value n))
    (hn : ¬ ((k : ℕ) = 2 ∧ a.level = 1 ∧ b.level = 1))
    (hp : β (-1) * α (-1) = (-1 : ℂ)^(k : ℕ)) (p : ℕ) :
    FourierTable m p (productFactor k α β t) where
  rows := (List.range p).map (factorPoly a b k t)
  analytic := analyticAt_cuspFunction_productFactor ..
  correct := by
    rw [first_coeffs_eq_map_range, List.map_map]
    exact List.map_congr_left fun n _ ↦ factorPoly_spec a b k t α β ha hb hn hp n

def principal (m p : ℕ) [NeZero m] (k t : ℕ+) (α β : DirichletCharacter ℂ 1) (he : Even (k : ℕ)) :
    FourierTable m p (productFactor k α β t) where
  rows := (Tactic.principalTable k t p).map fun x ↦ [x]
  analytic := analyticAt_cuspFunction_productFactor ..
  correct := by rw [Tactic.first_coeffs_principal _ _ _ _ he]; simp [List.map_map, Function.comp_def]

def convolution (p : ℕ) (xs ys : List Poly) : List Poly :=
  let a := xs.toArray
  let b := ys.toArray
  (List.range p).map fun n ↦ Poly.sum (fun i ↦
    Poly.mul (a[i]?.getD []) (b[n-i]?.getD [])) (n+1)

private theorem read_val (xs : List Poly) (i : ℕ) :
    (xs.map val)[i]?.getD 0 = val (xs[i]?.getD []) := by
  simp only [List.getElem?_map]
  cases xs[i]? <;> simp

def product (w : ℕ) (a : FourierTable m p f) (b : FourierTable m p g) :
    FourierTable m p (productColumn w 1 f g) where
  rows := convolution p a.rows b.rows
  analytic := analyticAt_cuspFunction_productColumn_one _ a.analytic b.analytic
  correct := by
    rw [productColumn_one, Tactic.first_coeffs_mul a.analytic b.analytic, a.correct, b.correct]
    simp [Tactic.productWindow, Tactic.cauchyCoeff, convolution, List.map_map, Function.comp_def,
      -List.getElem?_map, read_val, Poly.val_sum, Poly.val_mul]

def empty (m p : ℕ) [NeZero m] : FourierTable m p (productCombination []) where
  rows := List.replicate p []
  analytic := Tactic.analytic_nil_column
  correct := by rw [Tactic.first_coeffs_nil_column]; simp

def cons {ts : List (ℂ × (ℍ → ℂ))} (s : Poly) (a : FourierTable m p f)
    (b : FourierTable m p (productCombination ts)) :
    FourierTable m p (productCombination ((val s,f) :: ts)) where
  rows := List.zipWith (fun x y ↦ Poly.add (Poly.mul s x) y) a.rows b.rows
  analytic := Tactic.analytic_cons_column _ _ _ a.analytic b.analytic
  correct := by
    have ha := congrArg List.length a.correct
    have hb := congrArg List.length b.correct
    simp only [first_coeffs_length, List.length_map] at ha hb
    apply List.ext_getElem
    · simp [← ha, ← hb]
    · intro i hi hi'
      have hp : i < p := by simpa using hi
      rw [first_coeffs_getElem p _ i hi]
      change (qExpansion 1 ((val s) • f + productCombination ts)).coeff i = _
      have hs : Tactic.AnalyticAtInfty (val s • f) := by
        unfold Tactic.AnalyticAtInfty
        rw [cuspFunction_smul a.analytic.continuousAt]
        exact analyticAt_const.smul a.analytic
      rw [UpperHalfPlane.qExpansion_add hs b.analytic, UpperHalfPlane.qExpansion_smul a.analytic,
        map_add, PowerSeries.coeff_smul, smul_eq_mul, coeff_of_prefix a.correct i hp,
        coeff_of_prefix b.correct i hp]
      simp [Poly.val_add, Poly.val_mul]

def normalize (lower : Poly) (hr : ZMod.stdAddChar (1 : ZMod m)^lower.length = val lower)
    (t : FourierTable m p f) : FourierTable m p f where
  rows := t.rows.map fun x ↦ Poly.trim (Poly.reduce lower x)
  analytic := t.analytic
  correct := by simpa [List.map_map, Function.comp_def, Poly.val_trim, Poly.val_reduce lower hr]
      using t.correct

/-- Seal the verified finite arithmetic at each shared factor or product. -/
def replaceRows (t : FourierTable m p f) (xs : List Poly) (h : t.rows = xs) : FourierTable m p f :=
  ⟨xs, t.analytic, h ▸ t.correct⟩

def take (t : FourierTable m p f) (q : ℕ) (h : q ≤ p) : FourierTable m q f where
  rows := t.rows.take q
  analytic := t.analytic
  correct := by simpa using Tactic.prefix_of_prefix t.correct q h

end FourierTable

private theorem evalAt_fold (z : ℂ) (xs : List Poly) :
    Poly.evalAt z (xs.foldr Poly.add []) = (xs.map (Poly.evalAt z)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Poly.AtRoot.val_add, ih]

/-- Check the left-inverse identity in rational polynomial coordinates. -/
abbrev IsDual {d : ℕ} (lower : Poly) (a b : Matrix (Fin d) (Fin d) Poly) : Prop :=
  ∀ i j, Poly.trim (Poly.reduce lower ((List.ofFn fun t ↦ Poly.mul (a i t) (b t j)).foldr
    Poly.add [])) = if i = j then [1] else []

/-- A checked polynomial identity gives a left inverse at every complex root
that satisfies the supplied monic relation. -/
theorem checkedDualAt {d : ℕ} {z : ℂ} (lower : Poly)
    (hr : z ^ lower.length = Poly.evalAt z lower) (a b : Matrix (Fin d) (Fin d) Poly)
    (h : IsDual lower a b) (i j : Fin d) :
    ∑ t, Poly.evalAt z (a i t) * Poly.evalAt z (b t j) = (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
  have he := congrArg (Poly.evalAt z) (h i j)
  simpa [Poly.AtRoot.val_trim, Poly.AtRoot.val_reduce lower hr, evalAt_fold, Poly.AtRoot.val_mul,
    Function.comp_def, Fin.sum_ofFn, Matrix.one_apply, apply_ite] using he

/-- Specialize the left-inverse certificate to PARI's cyclotomic embedding. -/
theorem checkedDual {d : ℕ} (lower : Poly)
    (hr : ZMod.stdAddChar (1 : ZMod m)^lower.length = val lower)
    (a b : Matrix (Fin d) (Fin d) Poly)
    (h : IsDual lower a b) (i j : Fin d) :
    ∑ t, val (a i t) * val (b t j) = (1 : Matrix (Fin d) (Fin d) ℂ) i j :=
  checkedDualAt lower hr a b h i j

end WeightTwoCusps.Eisenstein.CuspBasis
