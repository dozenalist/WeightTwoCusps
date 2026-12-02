module

public import Eisenstein.TorsionWeightTwo
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Character

/-! # Character-weighted torsion Eisenstein series in weight two

The finite character-weighted sum of regularized torsion forms descends
to Γ₁(N) with nebentypus the product of the two characters. The construction
does not require primitivity.
-/

@[expose] public noncomputable section

open ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TauCeti.EisensteinSeries
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein

variable {N : ℕ} [NeZero N]

/-- The least nonnegative integral lifts of the two torsion coordinates. -/
def liftTorsion (a : Fin 2 → ZMod N) (i : Fin 2) : ℤ := (a i).val

private theorem cast_liftTorsion (a : Fin 2 → ZMod N) : (↑) ∘ liftTorsion a = a := by
  ext i
  simp [liftTorsion]

/-- A finite residue-weighted sum of regularized torsion forms. -/
def weightedTorsionWeightTwo (W : (Fin 2 → ZMod N) → ℂ) : ModularForm (Gamma N) 2 :=
  ∑ a, W a • torsionWeightTwoMF N (liftTorsion a)

private theorem coe_weightedTorsionWeightTwo (W : (Fin 2 → ZMod N) → ℂ) :
    ⇑(weightedTorsionWeightTwo W) = ∑ a, W a • torsionWeightTwo N (liftTorsion a) := by
  simp only [weightedTorsionWeightTwo, FunLike.coe_sum, FunLike.coe_smul]
  rfl

/-- For a zero-average weight the unshifted regularizing rows cancel.
This expresses the modular form as a sum of ordinary horizontal rows. -/
theorem weightedTorsionWeightTwo_eq_tsum_rows (W : (Fin 2 → ZMod N) → ℂ) (hW : ∑ a, W a = 0) (z : ℍ) :
    weightedTorsionWeightTwo W z = ∑' c : ℤ, ∑ a : Fin 2 → ZMod N,
      W a * torsionWeightTwoRow N (N*c+liftTorsion a 0) (liftTorsion a 1) z := by
  simp only [coe_weightedTorsionWeightTwo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    torsionWeightTwo_eq_tsum_rows, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun a _ ↦ (summable_torsionWeightTwo_rows N (liftTorsion a) z).mul_left (W a))]
  apply tsum_congr
  intro c
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW, zero_mul, sub_zero]

private theorem torsionWeightTwo_lift_slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    torsionWeightTwo N (liftTorsion a) ∣[(2 : ℤ)] γ =
    torsionWeightTwo N (liftTorsion (a ᵥ* (γ : SL(2, ZMod N)))) := by
  rw [torsionWeightTwo_slash]
  apply torsionWeightTwo_congr
  intro i
  have h := congrFun (intCast_comp_vecMul (N := N) (liftTorsion a) γ) i
  simpa [cast_liftTorsion, liftTorsion] using h

/-- Slashing the weighted form permutes its residue weights by the inverse matrix. -/
theorem weightedTorsionWeightTwo_slash (W : (Fin 2 → ZMod N) → ℂ) (γ : SL(2, ℤ)) :
    ⇑(weightedTorsionWeightTwo W) ∣[(2 : ℤ)] γ =
      ⇑(weightedTorsionWeightTwo (fun a ↦ W (a ᵥ* ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N))))) := by
  let A : SL(2, ZMod N) := γ
  let e : (Fin 2 → ZMod N) ≃ₗ[ZMod N] (Fin 2 → ZMod N) := Matrix.toLinearEquivRight'OfInv
    (M := ((A⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) (M' := A.val)
    (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  have he (a : Fin 2 → ZMod N) : e a = a ᵥ* (γ : SL(2, ZMod N)) := rfl
  have he' (a : Fin 2 → ZMod N) : e.symm a = a ᵥ* ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) := by
    change a ᵥ* (A⁻¹ : SL(2, ZMod N)).val = _
    rw [show ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) = A⁻¹ from map_inv _ _]
  simp only [coe_weightedTorsionWeightTwo, SlashAction.sum_slash, SL_smul_slash,
    torsionWeightTwo_lift_slash, ← he, ← he']
  rw [← e.toEquiv.sum_comp (fun a ↦ W (e.symm a) • torsionWeightTwo N (liftTorsion a))]
  simp

variable {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (huv : u*v ∣ N)

private theorem sum_zmod_val (n : ℕ) [NeZero n] (f : ℕ → ℂ) :
    ∑ x : ZMod n, f x.val = ∑ i ∈ Finset.range n, f i := by
  cases n with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n => exact Fin.sum_univ_eq_sum_range f (n+1)

private theorem sum_period_blocks (f : ℕ → ℂ) (m t : ℕ) :
    ∑ x ∈ Finset.range (m*t), f x =
      ∑ j ∈ Finset.range t, ∑ r ∈ Finset.range m, f (m*j+r) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem sum_char_blocks {m k : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (hχ : χ ≠ 1) (hd : m ∣ k) : ∑ r ∈ Finset.range k, χ (r : ZMod m) = 0 := by
  obtain ⟨t,rfl⟩ := hd
  have h := sum_zmod_val m (fun i ↦ χ (i : ZMod m))
  simp only [ZMod.natCast_zmod_val] at h
  rw [sum_period_blocks]
  simp [← h, MulChar.sum_eq_zero_of_ne_one hχ]

/-- The finite weight has average zero as soon as either character is nontrivial. -/
theorem sum_charWeight_eq_zero (huv : u*v ∣ N) (hne : ψ ≠ 1 ∨ φ ≠ 1) :
    ∑ a : Fin 2 → ZMod N, charWeight N ψ φ a = 0 := by
  let : NeZero u := ⟨by rintro rfl; exact NeZero.ne N (by simpa using huv)⟩
  let : NeZero v := ⟨by rintro rfl; exact NeZero.ne N (by simpa using huv)⟩
  let F (i : ℕ) := if v ∣ i then ψ ((i/v : ℕ) : ZMod u) else 0
  let G (i : ℕ) := φ⁻¹ (i : ZMod v)
  have hf (x y : ZMod N) : charWeight N ψ φ ![x,y] = F x.val * G y.val := by
    have h := charWeight_intCast ψ φ huv (liftTorsion ![x,y])
    rw [cast_liftTorsion] at h
    simpa only [liftTorsion, F, G, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.natCast_dvd_natCast, ← Int.natCast_div, Int.cast_natCast, ite_mul, zero_mul] using h
  rw [← (finTwoArrowEquiv (ZMod N)).symm.sum_comp (charWeight N ψ φ), Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, hf, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_zmod_val N F, sum_zmod_val N G]
  rcases hne with hψ | hφ
  · suffices h : ∑ x ∈ Finset.range N, F x = 0 by rw [h, zero_mul]
    obtain ⟨t,ht⟩ := huv
    rw [ht, show u*v*t = v*(u*t) by ring, sum_period_blocks]
    have hb (j : ℕ) : ∑ r ∈ Finset.range v, F (v*j+r) = ψ (j : ZMod u) := by
      rw [Finset.sum_eq_single 0]
      · simp [F, NeZero.pos v]
      · intro r hr h0
        have hd : ¬v ∣ r := fun h ↦ h0 (Nat.eq_zero_of_dvd_of_lt h (Finset.mem_range.mp hr))
        simp [F, Nat.dvd_add_right (Nat.dvd_mul_right v j), hd]
      · simp [NeZero.pos v]
    simpa only [hb] using sum_char_blocks ψ hψ (dvd_mul_right u t)
  · exact mul_eq_zero_of_right _ (sum_char_blocks φ⁻¹ (inv_ne_one.mpr hφ) (dvd_of_mul_left_dvd huv))

/-- The character-weighted torsion sum transforms under Γ₀(N) by ψ(d)φ(d). -/
theorem charTorsionWeightTwo_slash (huv : u*v ∣ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ⇑(weightedTorsionWeightTwo (charWeight N ψ φ)) ∣[(2 : ℤ)] γ =
      (ψ (γ 1 1 : ZMod u) * φ (γ 1 1 : ZMod v)) •
        ⇑(weightedTorsionWeightTwo (charWeight N ψ φ)) := by
  rw [weightedTorsionWeightTwo_slash]
  simp only [coe_weightedTorsionWeightTwo, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have h := charWeight_vecMul_inv ψ φ huv hγ (liftTorsion a)
  rwa [intCast_comp_vecMul, cast_liftTorsion] at h

/-- The regularized weight-two Eisenstein series for a character pair, on Γ₁(N). -/
def charTorsionWeightTwo (huv : u*v ∣ N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
  ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (weightedTorsionWeightTwo (charWeight N ψ φ)) fun γ hγ ↦ by
      obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
      obtain ⟨hg0,hg1⟩ := mem_Gamma1_iff.mp hg
      have h1 {m : ℕ} (hm : m ∣ N) : ((g 1 1 : ℤ) : ZMod m) = 1 := by
        rw [← map_intCast (ZMod.castHom hm (ZMod m)), hg1, map_one]
      have hslash : ⇑(weightedTorsionWeightTwo (charWeight N ψ φ)) ∣[(2 : ℤ)] mapGL ℝ g = _ :=
        (SL_slash (weightedTorsionWeightTwo (charWeight N ψ φ) : ℍ → ℂ) g).symm.trans
        (charTorsionWeightTwo_slash ψ φ huv hg0)
      rw [hslash, h1 (dvd_of_mul_right_dvd huv), h1 (dvd_of_mul_left_dvd huv),
        map_one, map_one, one_mul, one_smul]

@[simp] theorem coe_charTorsionWeightTwo :
    ⇑(charTorsionWeightTwo ψ φ huv) = ⇑(weightedTorsionWeightTwo (charWeight N ψ φ)) := by
  rw [charTorsionWeightTwo, ModularForm.coe_ofSlashInvariant]

/-- The ordinary rows giving the character form when at least one character is nontrivial. -/
theorem charTorsionWeightTwo_eq_tsum_rows (hne : ψ ≠ 1 ∨ φ ≠ 1) (z : ℍ) :
    charTorsionWeightTwo ψ φ huv z = ∑' c : ℤ, ∑ a : Fin 2 → ZMod N,
      charWeight N ψ φ a * torsionWeightTwoRow N (N*c+liftTorsion a 0) (liftTorsion a 1) z := by
  rw [coe_charTorsionWeightTwo]
  exact weightedTorsionWeightTwo_eq_tsum_rows _ (sum_charWeight_eq_zero ψ φ huv hne) z

/-- The unnormalized character torsion form has the prescribed nebentypus. -/
theorem charTorsionWeightTwo_mem_modFormCharSpace :
    charTorsionWeightTwo ψ φ huv ∈ modFormCharSpace 2
      (ψ.changeLevel (dvd_of_mul_right_dvd huv) * φ.changeLevel (dvd_of_mul_left_dvd huv)).toUnitHom := by
  rw [mem_modFormCharSpace_iff_nebentypus]
  intro g
  have hslash : ⇑(weightedTorsionWeightTwo (charWeight N ψ φ)) ∣[(2 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _ :=
    (SL_slash (weightedTorsionWeightTwo (charWeight N ψ φ) : ℍ → ℂ) (g : SL(2, ℤ))).symm.trans
    (charTorsionWeightTwo_slash ψ φ huv g.2)
  rw [coe_charTorsionWeightTwo, hslash, MulChar.coe_toUnitHom, MulChar.coeToFun_mul,
    Pi.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd, DirichletCharacter.changeLevel_eq_cast_of_dvd]
  simp [Gamma0Map, ZMod.cast_intCast (dvd_of_mul_right_dvd huv), ZMod.cast_intCast (dvd_of_mul_left_dvd huv)]

end WeightTwoCusps.Eisenstein
