module

public import Eisenstein.CuspBasis.Search.MatrixComplete
import Init.Data.Range.Lemmas
import all Eisenstein.CuspBasis.Search.ReducedColumns
import all Eisenstein.CuspBasis.Search.FieldFaithful
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all TauCeti.Algebra.Polynomial.Coeff.List

/-! Euclidean division of the ascending power-basis lists used by pivot inversion. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search
open Polynomial hiding ofCoeffList ofCoeffList_cons ofCoeffList_nil
open TauCeti.Polynomial

private abbrev reprPoly (x : Poly) : ℚ[X] := ofCoeffList x.reverse

private theorem repr_cons (a : ℚ) (x : Poly) :
    reprPoly (a::x) = reprPoly x * X + C a := by simp [reprPoly, ofCoeffList_concat]

private theorem repr_trim (x : Poly) : reprPoly (Poly.trim x) = reprPoly x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    rw [Poly.trim]
    by_cases hz : a = 0 ∧ Poly.trim xs = []
    · rw [ite_eq_left hz, repr_cons, ← ih, hz.1, hz.2]; simp [reprPoly]
    · rw [ite_eq_right hz, repr_cons, repr_cons, ih]

private theorem repr_scale (s : ℚ) (x : Poly) :
    reprPoly (Poly.scale s x) = C s * reprPoly x := by
  by_cases hs : s = 0
  · simp [Poly.scale, hs, reprPoly]
  · simp [Poly.scale, hs, reprPoly, ← List.map_reverse, ofCoeffList_map_mul_left]

private theorem trim_head (x : Poly) :
    (Poly.trim x).reverse = [] ∨ (Poly.trim x).reverse.headD 0 ≠ 0 := by
  induction x with
  | nil => exact .inl rfl
  | cons a xs ih =>
    rw [Poly.trim]
    by_cases h : Poly.trim xs = []
    · by_cases ha : a = 0 <;> simp [ha,h]
    · have ne : (Poly.trim xs).reverse ≠ [] := by simpa using h
      have hh := ih.resolve_left ne
      rw [ite_eq_right (fun z => h z.2), List.reverse_cons]
      cases hr : (Poly.trim xs).reverse with
      | nil => contradiction
      | cons b bs => exact .inr (by simpa [hr] using hh)

private theorem trim_short_of_degree {x : Poly} {n : ℕ} (bound : (reprPoly x).degree < n) :
    (Poly.trim x).length ≤ n := by
  have h := trim_head x
  rcases h with h | h
  · have he := congrArg List.length h
    simp_all
  · have hd := natDegree_ofCoeffList (Or.inr h)
    have hn : reprPoly (Poly.trim x) ≠ 0 := by
      intro he
      apply h
      rw [← coeff_ofCoeffList_length_sub_one, show ofCoeffList _ = 0 from he, coeff_zero]
    rw [← repr_trim x, degree_eq_natDegree hn] at bound
    rw [Nat.cast_lt] at bound
    change (reprPoly (Poly.trim x)).natDegree = _ at hd
    simp only [List.length_reverse] at hd
    omega

private theorem cast_coeffList (xs : List ℤ) :
    (ofCoeffList xs).map (Int.castRingHom ℚ) = ofCoeffList (xs.map (fun x : ℤ => (x : ℚ))) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih => simp [ih]

private theorem repr_modulus (m : ℕ) :
    reprPoly ((ValueField.ofOrder m).lower.map Neg.neg ++ [1]) = cyclotomic m ℚ := by
  have he := congrArg (Polynomial.map (Int.castRingHom ℚ))
    (TauCeti.X_pow_add_ofCoeffList_tail_cyclotomicCoeffs m)
  simpa only [reprPoly, ValueField.ofOrder, List.map_map, List.map_reverse, Function.comp_def,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.reverse_reverse,
    neg_neg, ofCoeffList_cons, List.length_map, map_one, one_mul, Polynomial.map_add,
    Polynomial.map_pow, map_X, cast_coeffList, map_cyclotomic] using he

/-- The actual initial Euclidean pair is coprime for every nonzero reduced pivot. -/
theorem inverse_initial_coprime {m : ℕ} [NeZero m] {x : Poly}
    (hx : (ValueField.ofOrder m).Reduced x) (nz : x ≠ []) :
    IsCoprime (ofCoeffList (((ValueField.ofOrder m).lower.map Neg.neg ++ [1]).reverse))
      (ofCoeffList x.reverse) := by
  change IsCoprime (reprPoly _) (reprPoly x)
  rw [repr_modulus]
  apply ((cyclotomic.irreducible_rat (NeZero.pos m)).isCoprime_or_dvd _).resolve_right
  have hne : reprPoly x ≠ 0 := by
    intro hz
    have hv : cyclotomicValue m x = 0 := by
      change Poly.evalAt (ZMod.stdAddChar (1 : ZMod m)) x = 0
      rw [← eval_reverse, show ofCoeffList x.reverse = 0 from hz]
      simp
    exact nz (hx.1.symm.trans ((ValueField.trim_eq_nil_iff x hx.2).mpr hv))
  have deg := degree_ofCoeffList_lt x.reverse
  rw [List.length_reverse] at deg
  have short : x.length ≤ m.totient := by
    simpa [ValueField.ofOrder, TauCeti.length_cyclotomicCoeffs] using hx.2
  intro hd
  have lo := Polynomial.degree_le_of_dvd hd hne
  rw [degree_cyclotomic] at lo
  exact (not_lt_of_ge lo) (lt_of_lt_of_le deg (by exact_mod_cast short))

/-- The quotient with its negative sign is the coefficient added by the inverse loop. -/
theorem inverse_division_step (a : Poly) (c : ℚ) (hc : c ≠ 0) (tail : Poly) :
    let qr := divModByMonicList (tail.map (· / c)) a.reverse
    let q := Poly.scale (-(1 / c)) (Poly.trim qr.1.reverse)
    let rem := Poly.trim qr.2.reverse
    ofCoeffList rem.reverse =
      ofCoeffList a.reverse + ofCoeffList q.reverse * ofCoeffList (c :: tail) := by
  dsimp only
  change reprPoly (Poly.trim _) = reprPoly a + reprPoly (Poly.scale _ _) * _
  rw [repr_trim, repr_scale, repr_trim]
  simp only [reprPoly, List.reverse_reverse]
  obtain h := ofCoeffList_divModByMonicList (tail.map (· / c)) a.reverse
  have normalize : ofCoeffList (tail.map (· / c)) = C (1 / c) * ofCoeffList tail := by
    simp [div_eq_inv_mul, ofCoeffList_map_mul_left]
  rw [normalize, List.length_map] at h
  rw [ofCoeffList_cons, h, map_neg, mul_add]
  have cancel : C (1 / c) * C c = (1 : ℚ[X]) := by rw [← map_mul]; simp [hc]
  linear_combination
    (X ^ tail.length * ofCoeffList (divModByMonicList (tail.map (· / c)) a.reverse).1) * cancel

/-- Each nonconstant divisor strictly shortens the remainder, including a zero remainder. -/
theorem inverse_remainder_shorter (a tail : Poly) (c : ℚ) :
    (Poly.trim (divModByMonicList (tail.map (· / c)) a.reverse).2.reverse).length <
      (c::tail).length := by
  apply Nat.lt_succ_of_le
  apply (length_trim _).trans
  simp [length_divModByMonicList_snd]

/-- The actual inverse loop preserves coprimality of its two successive remainders. -/
theorem inverse_remainder_coprime (a tail : Poly) (c : ℚ) (hc : c ≠ 0)
    (cop : IsCoprime (ofCoeffList a.reverse) (ofCoeffList (c :: tail))) :
    let rem := Poly.trim (divModByMonicList (tail.map (· / c)) a.reverse).2.reverse
    IsCoprime (ofCoeffList (c::tail)) (ofCoeffList rem.reverse) := by
  dsimp only
  rw [inverse_division_step a c hc tail]
  obtain ⟨u,v,h⟩ := cop
  let q := Poly.scale (-(1/c))
    (Poly.trim (divModByMonicList (tail.map (· / c)) a.reverse).1.reverse)
  refine ⟨v-u*(reprPoly q), u, ?_⟩
  change (v-u*(reprPoly q))*_ + u*(reprPoly a + reprPoly q * _) = 1
  linear_combination h

private theorem quotient_reduced {m : ℕ} [NeZero m] (a tail : Poly) (c : ℚ)
    (ha : a.length ≤ (ValueField.ofOrder m).lower.length + 1) (ht : 0 < tail.length) :
    (ValueField.ofOrder m).Reduced
      (Poly.scale (-(1 / c))
        (Poly.trim (divModByMonicList (tail.map (· / c)) a.reverse).1.reverse)) := by
  apply ValueField.Reduced.scale
  refine ⟨trim_idem _, trim_short_of_degree ?_⟩
  let t := tail.map (· / c)
  change (ofCoeffList (divByMonicList t a.reverse).reverse.reverse).degree < _
  rw [List.reverse_reverse, ofCoeffList_divByMonicList]
  by_cases h : ofCoeffList a.reverse = 0
  · simp [h]
  apply lt_of_lt_of_le (degree_divByMonic_lt _ _ h (by
    rw [degree_X_pow_add_ofCoeffList]
    simpa [t] using ht))
  have deg := degree_ofCoeffList_lt a.reverse
  rw [List.length_reverse, degree_eq_natDegree h] at deg
  rw [degree_eq_natDegree h]
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ ((Nat.cast_lt.mp deg).trans_le ha))

private theorem remainder_ne_nil (a tail : Poly) (c : ℚ) (hc : c ≠ 0) (ht : 0 < tail.length)
    (cop : IsCoprime (ofCoeffList a.reverse) (ofCoeffList (c :: tail))) :
    Poly.trim (divModByMonicList (tail.map (· / c)) a.reverse).2.reverse ≠ [] := by
  intro h
  have cop' := inverse_remainder_coprime a tail c hc cop
  simp only [h, List.reverse_nil, ofCoeffList_nil, isCoprime_zero_right] at cop'
  have zero := Polynomial.natDegree_eq_zero_of_isUnit cop'
  rw [natDegree_ofCoeffList (Or.inr (by simpa using hc))] at zero
  exact ht.ne' (by simpa using zero)

variable {m : ℕ} [NeZero m]
local notation "field" => ValueField.ofOrder m
local notation "val" => cyclotomicValue m

private theorem eval_reprPoly (a : Poly) :
    (reprPoly a).eval₂ (algebraMap ℚ ℂ) (ZMod.stdAddChar (1 : ZMod m)) = val a :=
  eval_reverse _ a

private theorem eval_modulus :
    val ((field).lower.map Neg.neg ++ [1]) = 0 := by
  rw [← eval_reprPoly, repr_modulus, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact (stdAddChar_primitive m).isRoot_cyclotomic (NeZero.pos m)

private theorem inverse_step (a b x u v tail : Poly) (c : ℚ)
    (rev : b.reverse = c :: tail) (hc : c ≠ 0) (ht : 0 < tail.length)
    (ha : a.length ≤ (field).lower.length + 1)
    (cop : IsCoprime (reprPoly a) (reprPoly b)) (hu : (field).Reduced u)
    (hv : (field).Reduced v) (au : val a = val u * val x) (bv : val b = val v * val x) :
    let qr := divModByMonicList (tail.map (· / c)) a.reverse
    let r := Poly.trim qr.2.reverse
    let w := addVal u ((field).mul (Poly.scale (-(1 / c)) (Poly.trim qr.1.reverse)) v)
    r.length < b.length ∧ r ≠ [] ∧ IsCoprime (reprPoly b) (reprPoly r) ∧
      (field).Reduced w ∧ val r = val w * val x := by
  intro qr r w
  let q := Poly.scale (-(1 / c)) (Poly.trim qr.1.reverse)
  have cop' : IsCoprime (reprPoly a) (ofCoeffList (c :: tail)) := by rwa [← rev]
  refine ⟨?_, remainder_ne_nil a tail c hc ht cop', ?_, ?_, ?_⟩
  · have h := congrArg List.length rev
    rw [List.length_reverse] at h
    rw [h]
    exact inverse_remainder_shorter a tail c
  · unfold reprPoly
    rw [rev]
    exact inverse_remainder_coprime a tail c hc cop'
  · exact hu.add ((quotient_reduced a tail c ha ht).mul (ValueField.lower_length_pos m) hv)
  · have div : reprPoly r = reprPoly a + reprPoly q * reprPoly b := by
      unfold reprPoly
      rw [rev]
      exact inverse_division_step a c hc tail
    change val r = val (addVal u ((field).mul q v)) * val x
    rw [← eval_reprPoly, div, eval₂_add, eval₂_mul, eval_reprPoly, eval_reprPoly,
      eval_reprPoly, au, bv, eval_addVal, ValueField.eval_mul, add_mul, mul_assoc]

-- This is the body of the executable `forIn`, factored out for induction over its fuel.
private abbrev inverseIteration (f : ValueField) (_ : ℕ)
    (s : Option Poly × Poly × Poly × Poly × Poly) :
    Except String (ForInStep (Option Poly × Poly × Poly × Poly × Poly)) :=
  let a := s.2.1
  let b := s.2.2.1
  let u := s.2.2.2.1
  let v := s.2.2.2.2
  match b.reverse with
  | [] => pure (.done (none, a, b, u, v))
  | [c] => pure (.done (some (Poly.scale (1 / c) v), a, b, u, v))
  | c :: tail =>
    match divModByMonicList (tail.map (· / c)) a.reverse with
    | (quot, rem) =>
      let q := Poly.scale (-(1 / c)) (Poly.trim quot.reverse)
      pure (.yield (none, b, Poly.trim rem.reverse, v, addVal u (f.mul q v)))

private theorem inverse_loop (fuel : List ℕ) (x a b u v : Poly)
    (ha : a.length ≤ (field).lower.length + 1) (hb : (field).Reduced b)
    (nz : b ≠ []) (enough : b.length ≤ fuel.length)
    (cop : IsCoprime (reprPoly a) (reprPoly b)) (hu : (field).Reduced u)
    (hv : (field).Reduced v) (au : val a = val u * val x) (bv : val b = val v * val x) :
    ∃ c s, forIn fuel (none, a, b, u, v) (inverseIteration field) = .ok (some c, s) ∧
      (field).Reduced c ∧ val c * val x = 1 := by
  induction fuel generalizing a b u v with
  | nil => simp [nz] at enough
  | cons i rest ih =>
    have head := trim_head b
    rw [hb.1] at head
    have lead := head.resolve_left (by simpa using nz)
    cases rev : b.reverse with
    | nil => simp [rev] at lead
    | cons c tail =>
      have hc : c ≠ 0 := by simpa [rev] using lead
      cases tail with
      | nil =>
        refine ⟨Poly.scale (1 / c) v, (a, b, u, v), ?_, hv.scale _, ?_⟩
        · simp only [List.forIn_cons, inverseIteration, rev, bind, Except.bind, pure, Except.pure]
        · have beq : b = [c] := by simpa using congrArg List.reverse rev
          rw [Poly.val_scale, mul_assoc, ← bv, beq]
          simp [hc]
      | cons d tail =>
        let qr := divModByMonicList ((d :: tail).map (· / c)) a.reverse
        let r := Poly.trim qr.2.reverse
        let q := Poly.scale (-(1 / c)) (Poly.trim qr.1.reverse)
        let w := addVal u ((field).mul q v)
        obtain ⟨lt, ne, newCop, red, eval⟩ := inverse_step a b x u v _ c rev hc
          (by simp) ha cop hu hv au bv
        have hr : (field).Reduced r := ⟨trim_idem _, lt.le.trans hb.2⟩
        have len : r.length ≤ rest.length := Nat.le_of_lt_succ (lt.trans_le enough)
        obtain ⟨z, s, run, canon, spec⟩ := ih b r v w (Nat.le_succ_of_le hb.2)
          hr ne len newCop hv red bv eval
        refine ⟨z, s, ?_, canon, spec⟩
        rw [List.forIn_cons]
        have step : inverseIteration field i (none, a, b, u, v) =
            .ok (.yield (none, b, r, v, w)) := by
          simp only [inverseIteration, rev, q, w, r, qr, pure, Except.pure]
        rw [step]
        exact run

/-- Every nonzero canonical pivot in a cyclotomic field has an executable inverse
which is canonical and represents the reciprocal in the chosen complex embedding. -/
theorem invertsPivots (m : ℕ) [NeZero m] : InvertsPivots m := by
  intro x hx nz
  let f := ValueField.ofOrder m
  have one : f.Reduced [1] := ⟨by decide, ValueField.lower_length_pos m⟩
  obtain _ | ⟨a, _ | ⟨b, tail⟩⟩ := x
  · contradiction
  · have ha : a ≠ 0 := by
      rintro rfl
      have := hx.1
      simp [Poly.trim] at this
    exact ⟨_, rfl, one.scale _, by simp [Poly.val_scale, ha]⟩
  let x := a :: b :: tail
  let r := ([:f.lower.length + 1] : Std.Legacy.Range)
  let fuel := List.range' r.start r.size r.step
  have enough : x.length ≤ fuel.length := by
    simpa [fuel, r] using (show x.length ≤ f.lower.length + 1 from Nat.le_succ_of_le hx.2)
  obtain ⟨z, s, run, canon, spec⟩ := inverse_loop fuel x (f.lower.map Neg.neg ++ [1]) x
    [] [1] (by simp [f]) hx nz enough (inverse_initial_coprime hx nz) f.reduced_nil one
    (by rw [eval_modulus, Poly.val_nil, zero_mul]) (by simp)
  refine ⟨z, ?_, canon, spec⟩
  simp only [ValueField.inverse, Std.Legacy.Range.forIn_eq_forIn_range']
  conv =>
    pattern forIn _ _ _
    change forIn fuel (none, f.lower.map Neg.neg ++ [1], x, [], [1]) (inverseIteration f)
    rw [run]
  rfl

end WeightTwoCusps.Eisenstein.CuspBasis.Search
