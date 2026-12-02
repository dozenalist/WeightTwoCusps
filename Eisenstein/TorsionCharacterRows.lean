module

public import Eisenstein.TorsionCharacter

/-! # The iterated ordinary series for character-weighted torsion forms

At fixed height the summed horizontal rows decay geometrically in the
absolute value of their first coordinate. This permits reindexing the
outer sum over complete residue classes after taking the horizontal sums.
-/

@[expose] public noncomputable section

open _root_.EisensteinSeries UpperHalfPlane Matrix
open TauCeti.EisensteinSeries

namespace WeightTwoCusps.Eisenstein

variable {N : ℕ} [NeZero N]

/-- Split an absolutely convergent integer sum into consecutive complete residue blocks. -/
private theorem tsum_zmod_blocks (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑' j : ℤ, ∑ r : ZMod N, f (N*j+r.val) := by
  cases N with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    let e := (Int.divModEquiv (n+1)).symm
    have hp := (e.summable_iff.mpr hf).tsum_prod
    simp only [Function.comp_apply] at hp
    rw [← e.tsum_eq f, hp]
    apply tsum_congr
    intro j
    rw [tsum_fintype]
    change (∑ r : Fin (n+1), f (e (j,r))) = ∑ r : Fin (n+1), f (((n+1 : ℕ):ℤ)*j+r.val)
    apply Finset.sum_congr rfl
    intro r _
    simp [e, mul_comm]

private theorem tsum_zmod_columns (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑ r : ZMod N, ∑' j : ℤ, f (N*j+r.val) := by
  rw [tsum_zmod_blocks (N := N) f hf]
  apply Summable.tsum_finsetSum
  intro r _
  have hi : Function.Injective (fun j : ℤ ↦ (N:ℤ)*j + (r.val : ℤ)) := fun _ _ h ↦
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N)) (add_right_cancel h)
  exact hf.comp_injective hi

/-- At any fixed height the horizontal sums converge absolutely in the first coordinate. -/
theorem summable_torsionWeightTwoRow_left (N : ℕ) [NeZero N] (b : ℤ) (z : ℍ) :
    Summable (fun c : ℤ ↦ torsionWeightTwoRow N c b z) := by
  let r := Real.exp (-2 * Real.pi * z.im / N)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) z.2)
      (Nat.cast_pos.mpr (NeZero.pos N)))
  let K := ‖(N : ℂ)⁻¹^2 * (-2 * Real.pi * Complex.I)^2‖ / (1-r)^2
  have hpos (c d : ℤ) (hc : 0 < c) : ‖torsionWeightTwoRow N c d z‖ ≤ K * r ^ c.natAbs := by
    let q := Function.Periodic.qParam N ((c : ℂ)*z+d)
    have hq : ‖q‖ = r ^ c.natAbs := by
      rw [show ‖q‖ = Real.exp (-2 * Real.pi * ((c : ℂ)*z+d).im / N) from
        Function.Periodic.norm_qParam .., ← Real.exp_nat_mul]
      congr 1
      simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
        zero_mul, Nat.cast_natAbs, abs_of_pos hc]
      change -2 * Real.pi * ((c : ℝ) * z.im) / N = (c : ℝ) * (-2 * Real.pi * z.im / N)
      ring
    have hq' : ‖q‖ ≤ r := hq.le.trans (pow_le_of_le_one hr.le hr'.le (Int.natAbs_ne_zero.mpr hc.ne'))
    have hd : 1-r ≤ ‖1-q‖ := by
      calc 1-r ≤ 1-‖q‖ := by linarith
           _ ≤ ‖1-q‖ := by simpa using norm_sub_norm_le (1 : ℂ) q
    have h1 := sub_pos.mpr hr'
    have hd' : (1-r)^2 ≤ ‖1-q‖^2 := by gcongr
    rw [torsionWeightTwoRow_pos N hc]
    change ‖_ * (q / (1-q)^2)‖ ≤ _
    rw [norm_mul, norm_div, norm_pow, hq]
    calc
      _ ≤ ‖(N : ℂ)⁻¹^2 * (-2 * Real.pi * Complex.I)^2‖ * (r^c.natAbs / (1-r)^2) := by gcongr
      _ = _ := by unfold K; ring
  have hgeom : Summable (fun c : ℤ ↦ r^c.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := summable_geometric_of_lt_one hr.le hr'
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using And.intro h h
  apply (hgeom.mul_left (max K ‖torsionWeightTwoRow N 0 b z‖)).of_norm_bounded
  intro c
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [← torsionWeightTwoRow_neg]
    exact (hpos _ _ (neg_pos.mpr hc)).trans (by
      rw [Int.natAbs_neg]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hr.le _))
  · simp
  · exact (hpos _ _ hc).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg hr.le _))

private def residueRow (W : (Fin 2 → ZMod N) → ℂ) (c : ℤ) (z : ℍ) : ℂ :=
  ∑ b : ZMod N, W ![(c : ZMod N),b] * torsionWeightTwoRow N c b.val z

private theorem summable_residueRow (W : (Fin 2 → ZMod N) → ℂ) (z : ℍ) :
    Summable (fun c : ℤ ↦ residueRow W c z) := by
  have hb (b : ZMod N) : Summable (fun c : ℤ ↦ W ![(c : ZMod N),b] * torsionWeightTwoRow N c b.val z) := by
    apply ((summable_torsionWeightTwoRow_left N (b.val : ℤ) z).norm.mul_left (∑ a, ‖W a‖)).of_norm_bounded
    intro c
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a ↦ ‖W a‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)
  exact (hasSum_sum fun b (_ : b ∈ Finset.univ) ↦ (hb b).hasSum).summable

private theorem residueRow_eq_tsum (W : (Fin 2 → ZMod N) → ℂ) (c : ℤ) (z : ℍ) :
    residueRow W c z = ∑' d : ℤ, W ![(c : ZMod N), (d : ZMod N)] * eisSummand 2 ![c,d] z := by
  let f (d : ℤ) := W ![(c : ZMod N), (d : ZMod N)] * eisSummand 2 ![c,d] z
  have hS : Summable (fun d : ℤ ↦ eisSummand 2 ![c,d] z) := by
    simpa [eisSummand, _root_.zpow_neg] using linear_right_summable (z : ℂ) c (k := 2) (by decide)
  have hf : Summable f := by
    refine (hS.norm.mul_left (∑ a, ‖W a‖)).of_norm_bounded fun d ↦ ?_
    simp only [f, norm_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a ↦ ‖W a‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)) (norm_nonneg _)
  change residueRow W c z = ∑' d, f d
  rw [tsum_zmod_columns (N := N) f hf, residueRow]
  apply Finset.sum_congr rfl
  intro b _
  simp [f, torsionWeightTwoRow, tsum_mul_left]

private theorem weightedTorsionWeightTwo_eq_tsum_residueRow (W : (Fin 2 → ZMod N) → ℂ)
    (hW : ∑ a, W a = 0) (z : ℍ) :
    weightedTorsionWeightTwo W z = ∑' c : ℤ, residueRow W c z := by
  rw [weightedTorsionWeightTwo_eq_tsum_rows W hW, tsum_zmod_blocks (N := N) _ (summable_residueRow W z)]
  apply tsum_congr
  intro j
  rw [← (finTwoArrowEquiv (ZMod N)).symm.sum_comp, Fintype.sum_prod_type]
  simp [residueRow, liftTorsion]

variable {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- The ordinary character lattice sum, first summed over each horizontal line, equals
the regularized weight-two modular form. The resulting outer series is unconditionally summable. -/
theorem charTorsionWeightTwo_apply_eq_rows (huv : u*v ∣ N) (hne : ψ ≠ 1 ∨ φ ≠ 1) (z : ℍ) :
    charTorsionWeightTwo ψ φ huv z = ∑' c : ℤ, ψ c * ∑' d : ℤ,
      φ⁻¹ d * (((v*c : ℤ) : ℂ)*z+d) ^ (-(2 : ℤ)) ∧
    Summable (fun c : ℤ ↦ ψ c * ∑' d : ℤ, φ⁻¹ d * (((v*c : ℤ) : ℂ)*z+d) ^ (-(2 : ℤ))) := by
  let W := charWeight N ψ φ
  have hv : (v : ℤ) ≠ 0 := by
    exact_mod_cast (show v ≠ 0 by rintro rfl; exact NeZero.ne N (by simpa using huv))
  have hw (c d : ℤ) : W ![(c : ZMod N),(d : ZMod N)] =
      if (v : ℤ) ∣ c then ψ ((c/v : ℤ) : ZMod u) * φ⁻¹ (d : ZMod v) else 0 := by
    have he : ((↑) : ℤ → ZMod N) ∘ ![c,d] = ![(c : ZMod N),(d : ZMod N)] := by
      ext i
      fin_cases i <;> rfl
    have H := charWeight_intCast ψ φ huv ![c,d]
    rw [he] at H
    change charWeight N ψ φ _ = _
    rw [H]
    by_cases h : (v : ℤ) ∣ c <;> simp [h]
  have hi : Function.Injective (fun c : ℤ ↦ (v:ℤ)*c) := mul_right_injective₀ hv
  have hsupp : Function.support (fun c : ℤ ↦ residueRow W c z) ⊆ Set.range (fun c : ℤ ↦ (v:ℤ)*c) := by
    intro c hc
    by_contra h
    have hd : ¬(v:ℤ) ∣ c := fun ⟨j,hj⟩ ↦ h ⟨j,hj.symm⟩
    exact hc (by simp [residueRow_eq_tsum, hw, hd])
  have hT (c : ℤ) : residueRow W (v*c) z =
      ψ c * ∑' d : ℤ, φ⁻¹ d * (((v*c : ℤ) : ℂ)*z+d) ^ (-(2 : ℤ)) := by
    rw [residueRow_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    rw [hw ((v:ℤ)*c) d, ite_eq_left (dvd_mul_right ..), Int.mul_ediv_cancel_left _ hv]
    simp [eisSummand, mul_assoc]
  refine ⟨?_, ((summable_residueRow W z).comp_injective hi).congr hT⟩
  rw [coe_charTorsionWeightTwo, weightedTorsionWeightTwo_eq_tsum_residueRow _ (sum_charWeight_eq_zero ψ φ huv hne),
    ← hi.tsum_eq hsupp]
  exact tsum_congr hT

end WeightTwoCusps.Eisenstein
