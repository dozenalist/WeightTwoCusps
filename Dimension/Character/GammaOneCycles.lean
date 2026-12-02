module

public import Dimension.Character.CharacterSum
public import Dimension.Gamma_1.CuspModel
public import Dimension.Gamma_1.TorsionFree
public import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Elliptic orbits and cusps on the full `Γ₁(N)` cover

We apply the trace argument of `Dimension.GroupTheory.ParabolicRank` to the
prime-order elliptic actions and identify projective translation cycles with
the double cosets used in the analytic lower bound.
-/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem gammaH_bot : gammaH (⊥ : Subgroup (ZMod N)ˣ) = Gamma1 N := by
  apply le_antisymm _ (gamma1_le_gammaH _)
  rintro g ⟨d, hd, rfl⟩
  exact (mem_Gamma1_iff_toHomUnits_eq_one d).mpr hd

omit [NeZero N] in
theorem gammaH_addMinusOne_bot :
    gammaH (addMinusOne (⊥ : Subgroup (ZMod N)ˣ)) = projectiveClosure (Gamma1 N) := by
  simp only [addMinusOne, bot_sup_eq]
  apply le_antisymm
  · rintro g ⟨d, hd, rfl⟩
    change (Gamma0Map N).toHomUnits d ∈ Subgroup.zpowers (-1 : (ZMod N)ˣ) at hd
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hd
    apply (mem_projectiveClosure_iff _ _).mpr
    rcases Int.even_or_odd j with he | ho
    · exact Or.inl ((mem_Gamma1_iff_toHomUnits_eq_one d).mpr (hj.symm.trans he.neg_one_zpow))
    · right
      have h := (mem_Gamma1_iff_toHomUnits_eq_one (Gamma0.negOne N * d)).mpr (by
        rw [map_mul, Gamma0Map_toHomUnits_negOne, ← hj, ho.neg_one_zpow, neg_one_mul, neg_neg])
      simpa only [Subgroup.coe_mul, Gamma0.coe_negOne, neg_one_mul, Subgroup.subtype_apply] using h
  · refine sup_le (gamma1_le_gammaH _) (Subgroup.zpowers_le.mpr ?_)
    exact ⟨Gamma0.negOne N, (Gamma0Map_toHomUnits_negOne (N := N)) ▸ Subgroup.mem_zpowers _,
      Gamma0.coe_negOne N⟩

omit [NeZero N] in
private theorem elliptic_cycles {L : Subgroup SL(2, ℤ)} [L.FiniteIndex] (hN : 4 ≤ N)
    (hL : L ≤ projectiveClosure (Gamma1 N)) (g : SL(2, ℤ)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ x : SL(2, ℤ) ⧸ L, g ^ p • x = x)
    (ht : (g : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨
      (g : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℤ).trace = -1) :
    p * Nat.card (cycles L g) = L.index := by
  have : IsEmpty (MulAction.fixedBy (SL(2, ℤ) ⧸ L) g) := ⟨by
    rintro ⟨x, hx⟩
    induction x using QuotientGroup.induction_on with
    | H a =>
      change g • (a : SL(2, ℤ) ⧸ L) = a at hx
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hx
      have hm : a⁻¹ * g * a ∈ L := by
        simpa [mul_inv_rev, mul_assoc] using L.inv_mem hx
      have hn := projectiveClosure_Gamma1_trace_ne N hN _ (hL hm)
      have tr : ((a⁻¹ * g * a : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace =
          (g : Matrix (Fin 2) (Fin 2) ℤ).trace := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
          ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
      rw [tr] at hn
      tauto⟩
  simpa only [Nat.card_of_isEmpty, mul_zero, add_zero] using
    prime_mul_card_cyclic_orbits _ L g p hp

private theorem stCube : (S * T) ^ 3 = (-1 : SL(2, ℤ)) :=
  P2MW.S_ModularCurve_six_mul_level_mul_finrank_parabolicHoms_Gamma_add_eq.BettiPrincipal.ST_pow_three

private theorem stTrace : ((S * T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T,
    Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  norm_num

theorem gamma1_two_mul_projective_s (hN : 4 ≤ N) :
    2 * Nat.card (cycles (projectiveClosure (Gamma1 N)) S) = gamma1ProjectiveIndex N := by
  apply elliptic_cycles hN le_rfl
  · intro x
    rw [show S ^ 2 = (-1 : SL(2, ℤ)) by apply Subtype.ext; simpa [sq] using S_mul_S_eq]
    exact neg_one_smul_coset _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) x
  · left
    rw [coe_S, Matrix.trace_fin_two_of]
    norm_num

theorem gamma1_three_mul_projective_st (hN : 4 ≤ N) :
    3 * Nat.card (cycles (projectiveClosure (Gamma1 N)) (S * T)) = gamma1ProjectiveIndex N := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply elliptic_cycles hN le_rfl
  · intro x
    rw [stCube]
    exact neg_one_smul_coset _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) x
  · exact Or.inr (Or.inl stTrace)

omit [NeZero N] in
theorem gamma1_three_mul_neg_st {L : Subgroup SL(2, ℤ)} [L.FiniteIndex] (hN : 4 ≤ N)
    (hL : L ≤ projectiveClosure (Gamma1 N)) :
    3 * Nat.card (cycles L (-(S*T))) = L.index := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply elliptic_cycles hN hL
  · intro x
    rw [show (-(S * T)) ^ 3 = (1 : SL(2, ℤ)) by rw [Odd.neg_pow (by decide : Odd 3), stCube, neg_neg]]
    exact one_smul _ _
  · right; right
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, stTrace]

/-- Inversion exchanges projective translation cycles and the usual cusp double cosets. -/
theorem card_projective_cusps_eq_doubleCoset (Γ : Subgroup SL(2, ℤ)) :
    Nat.card (cycles (projectiveClosure Γ) T) =
      Nat.card (DoubleCoset.Quotient (Γ : Set SL(2, ℤ))
        (projectiveClosure (Subgroup.zpowers T) : Set SL(2, ℤ))) := by
  let P := projectiveClosure Γ
  let B := projectiveClosure (Subgroup.zpowers T)
  have eqClass (a b : SL(2, ℤ)) :
      DoubleCoset.mk Γ B a = DoubleCoset.mk Γ B b ↔ cycleClass P T a⁻¹ = cycleClass P T b⁻¹ := by
    rw [DoubleCoset.eq, cycleClass_eq_iff]
    constructor
    · rintro ⟨h, hh, v, hv, rfl⟩
      rcases (mem_projectiveClosure_iff _ v).mp hv with hv | hv
      · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
        exact ⟨-j, ⟨h⁻¹, Subgroup.mem_sup_left (Γ.inv_mem hh)⟩, by simp [mul_assoc]⟩
      · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hv
        have hv' : v = -(T ^ j) := by rw [hj, neg_neg]
        refine ⟨-j, ⟨-h⁻¹, (mem_projectiveClosure_iff _ _).mpr
          (Or.inr (by simpa using Γ.inv_mem hh))⟩, ?_⟩
        simp [hv', mul_assoc]
    · rintro ⟨j, d, he⟩
      have hb : b = d.val⁻¹ * a * T ^ (-j) := by
        simpa [mul_assoc] using congrArg Inv.inv he
      rcases (mem_projectiveClosure_iff Γ d.val).mp d.property with hd | hd
      · exact ⟨d.val⁻¹, Γ.inv_mem hd, T ^ (-j),
          Subgroup.mem_sup_left ((Subgroup.zpowers T).zpow_mem (Subgroup.mem_zpowers _) _), hb⟩
      · refine ⟨-d.val⁻¹, ?_, -(T ^ (-j)), ?_, by simpa using hb⟩
        · simpa using Γ.inv_mem hd
        · apply (mem_projectiveClosure_iff _ _).mpr
          right
          simp
  let f : DoubleCoset.Quotient (Γ : Set SL(2, ℤ)) B → cycles P T :=
    Quotient.lift (fun a : SL(2, ℤ) ↦ cycleClass P T a⁻¹)
      (fun a b h ↦ (eqClass a b).mp (Quotient.sound h))
  symm
  apply Nat.card_eq_of_bijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        exact (eqClass a b).mpr
  · intro c
    refine ⟨DoubleCoset.mk Γ B c.out.out⁻¹, ?_⟩
    change cycleClass P T c.out.out⁻¹⁻¹ = c
    rw [inv_inv, cycleClass_out]

omit [NeZero N] in
/-- At `N ≥ 5` the sign acts freely on translation cycles. -/
theorem gamma1_card_cycles_translation (hN : 5 ≤ N) :
    Nat.card (cycles (Gamma1 N) T) = 2 * Nat.card (cycles (projectiveClosure (Gamma1 N)) T) :=
  (two_mul_projectiveGamma1Cusps_card N hN).symm


/-- The total cusp-form dimension predicted by the character formulas at `Γ₁(N)`
is the projective index term minus six times its cusp count. -/
theorem signedIntermediateEuler_bot (k : ℕ) (hN : 5 ≤ N) :
    signedIntermediateEuler k (⊥ : Subgroup (ZMod N)ˣ) =
      ((k : ℤ) - 1) * (gamma1ProjectiveIndex N : ℤ) -
        6 * (Nat.card (DoubleCoset.Quotient (Gamma1 N : Set SL(2, ℤ))
          (projectiveClosure (Subgroup.zpowers T) : Set SL(2, ℤ))) : ℤ) := by
  let P := projectiveClosure (Gamma1 N)
  have hs : 2 * (Nat.card (cycles P S) : ℤ) = (P.index : ℤ) := by
    exact_mod_cast gamma1_two_mul_projective_s (N := N) (by omega)
  have hr : 3 * (Nat.card (cycles P (S*T)) : ℤ) = (P.index : ℤ) := by
    exact_mod_cast gamma1_three_mul_projective_st (N := N) (by omega)
  have hrp : 3 * (Nat.card (cycles P (-(S*T))) : ℤ) = (P.index : ℤ) := by
    exact_mod_cast gamma1_three_mul_neg_st (L := P) (N := N) (by omega) le_rfl
  have hrr : 3 * (Nat.card (cycles (Gamma1 N) (-(S*T))) : ℤ) = ((Gamma1 N).index : ℤ) := by
    exact_mod_cast gamma1_three_mul_neg_st (L := Gamma1 N) (N := N) (by omega) le_sup_left
  have hi : 2 * (P.index : ℤ) = ((Gamma1 N).index : ℤ) := by
    exact_mod_cast two_mul_gamma1ProjectiveIndex N (by omega)
  have ht : (Nat.card (cycles (Gamma1 N) T) : ℤ) = 2 * (Nat.card (cycles P T) : ℤ) := by
    exact_mod_cast gamma1_card_cycles_translation hN
  rw [← card_projective_cusps_eq_doubleCoset, signedIntermediateEuler]
  split
  · rw [gammaH_addMinusOne_bot]
    change evenCycleEuler k P.index (Nat.card (cycles P S)) (Nat.card (cycles P (S*T)))
      (Nat.card (cycles P T)) = ((k : ℤ)-1) * P.index - 6 * (Nat.card (cycles P T) : ℤ)
    simp only [evenCycleEuler, hs, hr, sub_self, mul_zero, add_zero]
  · simp only [oddIntermediateEuler, gammaH_bot, gammaH_addMinusOne_bot, oddCycleEuler]
    change ((k : ℤ)-1) * (Gamma1 N).index + sixGammaThree k * (3 * _ - _) - 6 * _ -
      (((k : ℤ)-1) * P.index + sixGammaThree k * (3 * _ - _) - 6 * _) =
      ((k : ℤ)-1) * P.index - 6 * _
    rw [hrr, hrp, ht, ← hi]
    ring

end WeightTwoCusps.CharacterDimension
