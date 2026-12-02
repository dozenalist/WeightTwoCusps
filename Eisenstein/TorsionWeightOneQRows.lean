module

public import Eisenstein.TorsionWeightOneRows

/-! # Grouping the weight-one cotangent rows in residue classes -/

@[expose] public noncomputable section

open Complex UpperHalfPlane Filter Finset SummationFilter
open scoped Real Topology

namespace WeightTwoCusps.Eisenstein

private def positivePart (f : ℕ+ → ℂ) (k : ℤ) : ℂ :=
  if hk : 0 < k then f ⟨k.toNat, by omega⟩ else 0

private theorem positivePart_nat (f : ℕ+ → ℂ) (k : ℕ+) : positivePart f k = f k := by
  cases k with | mk k hk => simp [positivePart, hk]

private theorem positivePart_neg (f : ℕ+ → ℂ) (k : ℕ+) : positivePart f (-(k : ℤ)) = 0 := by
  apply dite_eq_right
  omega

private theorem positivePart_residue {N : ℕ} [NeZero N] (j : ℤ) (f : ℕ+ → ℂ) (hf : Summable f) :
    HasSum (fun c : ℤ ↦ positivePart f (N*c+j))
      (∑' k : ℕ+, if (k : ZMod N) = j then f k else 0) := by
  let g (k : ℤ) : ℂ := if (k : ZMod N) = j then positivePart f k else 0
  have posinj : Function.Injective fun k : ℕ+ ↦ (k : ℤ) := by
    intro a b h
    change ((a : ℕ) : ℤ) = ((b : ℕ) : ℤ) at h
    exact_mod_cast h
  have ht : HasSum g (∑' k : ℕ+, if (k : ZMod N) = j then f k else 0) := by
    apply (posinj.hasSum_iff ?_).mp
    · have h : Summable (fun k : ℕ+ ↦ if (k : ZMod N) = j then f k else 0) :=
        (hf.indicator {k | (k : ZMod N) = j}).congr (fun k ↦ by simp [Set.indicator])
      simpa [g, Function.comp_def, positivePart_nat] using h.hasSum
    · intro k hk
      by_cases h : 0 < k
      · exact (hk ⟨⟨k.toNat, by omega⟩, by simp; omega⟩).elim
      · simp [g, positivePart, h]
  have inj : Function.Injective (fun c : ℤ ↦ (N : ℤ)*c+j) := by
    intro x y h
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N)) (add_right_cancel h)
  have he := (inj.hasSum_iff (f := g) (fun k h ↦ ?_)).mpr ht
  · simpa [Function.comp_def, g, Int.cast_add, Int.cast_mul] using he
  · have hn : (k : ZMod N) ≠ j := by
      intro he
      obtain ⟨c, hc⟩ := (Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp he.symm))
      exact h ⟨c, by dsimp; omega⟩
    simp [g, hn]

private def signedLambert {N : ℕ} [NeZero N] (b : ZMod N) (z : ℍ) (k : ℤ) : ℂ :=
  positivePart (fun p ↦ torsionWeightOneLambert N p b z) k -
    positivePart (fun p ↦ torsionWeightOneLambert N p (-b) z) (-k)

private def residueLambert {N : ℕ} [NeZero N] (a b : ZMod N) (z : ℍ) : ℂ :=
  ∑' k : ℕ+, ((if (k : ZMod N) = a then torsionWeightOneLambert N k b z else 0) -
    (if (k : ZMod N) = -a then torsionWeightOneLambert N k (-b) z else 0))

private theorem hasSum_signedLambert {N : ℕ} [NeZero N] (j : ℤ) (b : ZMod N) (z : ℍ)
    (hL : ∀ b : ZMod N, Summable fun k : ℕ+ ↦ torsionWeightOneLambert N k b z) :
    HasSum (fun c : ℤ ↦ signedLambert b z (N*c+j)) (residueLambert j b z) := by
  let L (b : ZMod N) (p : ℕ+) := torsionWeightOneLambert N p b z
  have hp := positivePart_residue (N:=N) j (L b) (hL b)
  have hm := (Equiv.neg ℤ).hasSum_iff.mpr (positivePart_residue (N:=N) (-j) (L (-b)) (hL (-b)))
  have ht (b a : ZMod N) : Summable (fun p : ℕ+ ↦ if (p : ZMod N) = a then L b p else 0) :=
    ((hL b).indicator {p | (p : ZMod N) = a}).congr (fun p ↦ by simp [Set.indicator, L])
  rw [residueLambert, (ht b j).tsum_sub (ht (-b) (-j))]
  convert hp.sub hm using 1
  · ext c
    simp [signedLambert, L, mul_neg, sub_eq_add_neg, add_comm]
  · simp

private def cotConstant (N : ℕ) (k b : ℤ) : ℂ :=
  if k = 0 then cotRow ((b : ℂ)/N) else if 0 < k then -π*Complex.I else π*Complex.I

private theorem cotRow_signed (N : ℕ) [NeZero N] (k b : ℤ) (z : ℍ) :
    cotRow (((k : ℂ)*z+b)/N) = cotConstant N k b + (-2*π*Complex.I) * signedLambert (N := N) b z k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · let p : ℕ+ := ⟨(-k).toNat, by omega⟩
    have hpk : (p : ℤ) = -k := by dsimp [p]; omega
    have hk' : k = -(p : ℤ) := by omega
    rw [hk']
    have hp : 0 < (p : ℤ) := by exact_mod_cast p.pos
    simpa [signedLambert, positivePart_nat, positivePart_neg, cotConstant, hp, hp.not_gt,
      hp.ne', mul_neg, sub_eq_add_neg, add_comm] using cotRow_neg_lambert N p b z
  · simp [cotConstant, signedLambert, positivePart]
  · let p : ℕ+ := ⟨k.toNat, by omega⟩
    have hpk : (p : ℤ) = k := by dsimp [p]; omega
    rw [← hpk]
    have hp : 0 < (p : ℤ) := by exact_mod_cast p.pos
    simpa [signedLambert, positivePart_nat, positivePart_neg, cotConstant, hp, hp.not_gt,
      hp.ne', mul_neg, sub_eq_add_neg, add_comm] using cotRow_pos_lambert N p b z

private theorem cotRow_scaled (N : ℕ) [NeZero N] (c j b : ℤ) (z : ℍ) :
    cotRow ((c : ℂ)*z + ((j : ℂ)*z+b)/N) = cotConstant N (N*c+j) b +
      (-2*π*Complex.I) * signedLambert (N := N) b z (N*c+j) := by
  rw [← cotRow_signed]
  congr 1
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
  ring

private theorem constantDifference (N : ℕ) [NeZero N] (j b : ℕ) (hj : j < N) (c : ℤ) :
    cotConstant N (N*c+j) b - cotConstant N (N*c) 0 =
      if c=0 then cotConstant N j b else 0 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have h : (N:ℤ)*c ≤ (N:ℤ)*(-1) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have hj' : (j : ℤ) < N := by exact_mod_cast hj
    have h₁ : (N:ℤ)*c+j < 0 := by omega
    have h₂ : (N:ℤ)*c < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast NeZero.pos N) hc
    simp [cotConstant, hc.ne, h₁.ne, h₁.not_gt, h₂.ne, h₂.not_gt]
  · simp [cotConstant, cotRow, Complex.cot]
  · have h₂ : 0 < (N:ℤ)*c := mul_pos (by exact_mod_cast NeZero.pos N) hc
    have h₁ : 0 < (N:ℤ)*c+j := by omega
    simp [cotConstant, hc.ne', h₁.ne', h₁, h₂.ne', h₂]

private theorem cotRow_add_int (w : ℂ) (j : ℤ) : cotRow (w+j) = cotRow w := by
  rw [cotRow, cotRow, Complex.cot_pi_eq_exp_ratio, Complex.cot_pi_eq_exp_ratio, mul_add, Complex.exp_add]
  rw [mul_comm (2*π*Complex.I) (j : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- All horizontal rows, reindexed by their positive Fourier frequencies. -/
theorem torsionWeightOne_eq_const_add_lambert (N : ℕ) [NeZero N] (a b : ZMod N) (z : ℍ)
    (hL : ∀ b : ZMod N, Summable fun k : ℕ+ ↦ torsionWeightOneLambert N k b z) :
    torsionWeightOne N ![(a.val:ℤ),(b.val:ℤ)] z = torsionWeightOneFourierCoeff N a b 0 +
      (-2*π*Complex.I/N) * ∑' k : ℕ+, ((if (k : ZMod N) = a then torsionWeightOneLambert N k b z else 0) -
        (if (k : ZMod N) = -a then torsionWeightOneLambert N k (-b) z else 0)) := by
  let H (c : ℤ) := cotRow ((c : ℂ)*z)
  let Ha (c : ℤ) := cotRow ((c : ℂ)*z + ((a.val : ℂ)*z+b.val)/N)
  have h₀ : HasSum (fun c : ℤ ↦ signedLambert (0 : ZMod N) z (N*c)) 0 := by
    simpa [residueLambert] using hasSum_signedLambert (N:=N) 0 0 z hL
  have h₁ := hasSum_signedLambert (N:=N) (a.val : ℤ) b z hL
  have line (c : ℤ) : H c = cotConstant N (N*c) 0 + (-2*π*Complex.I) *
      signedLambert (0 : ZMod N) z (N*c) := by simpa [H] using cotRow_scaled N c 0 0 z
  have scaled (c : ℤ) : Ha c = cotConstant N (N*c+(a.val:ℤ)) b.val +
      (-2*π*Complex.I) * signedLambert b z (N*c+(a.val:ℤ)) := by
    simpa only [Ha, Int.cast_natCast, ZMod.natCast_zmod_val] using
      cotRow_scaled N c (a.val:ℤ) (b.val:ℤ) z
  have rows : HasSum (fun c ↦ Ha c - H c)
      (cotConstant N a.val b.val + (-2*π*Complex.I) * residueLambert a b z) := by
    have hr := (hasSum_ite_eq (0 : ℤ) (cotConstant N a.val b.val)).add ((h₁.sub h₀).mul_left (-2*π*Complex.I))
    convert hr using 1
    · ext c
      have h := constantDifference N a.val b.val a.val_lt c
      rw [scaled, line, ← h]
      ring
    · simp
  have hzero := h₀.summable.tendsto_cofinite_zero
  have pos : Tendsto H atTop (𝓝 (-π*Complex.I)) := by
    have ht := ((hzero.mono_left atTop_le_cofinite).const_mul (-2*π*Complex.I)).const_add (-π*Complex.I)
    simp only [mul_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0:ℤ)] with c hc
    have h : 0 < (N : ℤ)*c := mul_pos (by exact_mod_cast NeZero.pos N) hc
    simp [line, cotConstant, h.ne', h]
  have neg : Tendsto H atBot (𝓝 (π*Complex.I)) := by
    have ht := ((hzero.mono_left atBot_le_cofinite).const_mul (-2*π*Complex.I)).const_add (π*Complex.I)
    simp only [mul_zero, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_lt_atBot (0:ℤ)] with c hc
    have h : (N : ℤ)*c < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast NeZero.pos N) hc
    simp [line, cotConstant, h.ne, h.not_gt]
  have shift := symmetric_shift_sub H (π*Complex.I) (-π*Complex.I) neg pos a.val
  have rows' : HasSum (fun c ↦ Ha c - H c) _ (symmetricIco ℤ) := rows.mono_left (symmetricIco ℤ).le_atTop
  have combined := (rows'.mul_left (N : ℂ)⁻¹).sub (shift.mul_left ((N : ℂ)⁻¹*(N : ℂ)⁻¹))
  have actual := hasSum_torsionWeightOne_cotRows (N:=N) ![(a.val:ℤ),(b.val:ℤ)] z
  have eqn : torsionWeightOne N ![(a.val:ℤ),(b.val:ℤ)] z = _ :=
    tendsto_nhds_unique (actual.mono_left (symmetricIco ℤ).le_atTop) (combined.congr_fun (fun c ↦ by
      simp only [Ha, H, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast, Int.cast_add,
        add_mul, ← add_assoc]
      rw [show cotRow ((c : ℂ)*z + (a.val : ℂ)*z + (b.val : ℂ)) =
        cotRow ((c : ℂ)*z + (a.val : ℂ)*z) from cotRow_add_int _ (b.val : ℤ)]))
  rw [eqn]
  simp only [torsionWeightOneFourierCoeff, ite_true, residueLambert, cotConstant, Int.cast_natCast]
  by_cases ha : a = 0
  · subst a
    simp [cotRow, div_eq_mul_inv, mul_assoc]
    ring
  · have hv : (a.val : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ((ZMod.val_ne_zero a).mpr ha)
    have hpos : 0 < (a.val : ℤ) := by omega
    simp only [ha, hv, hpos, ite_false, ite_true]
    ring

end WeightTwoCusps.Eisenstein
