module

public import Dimension.Character.OrbitLifts
public import Dimension.Gamma_0.EllipticOrbits
public import Dimension.Character.Formula
import Mathlib.Tactic

/-! # Elliptic cycle counts for an even diamond character

A full cycle has central monodromy, which every even character kills. At a
singleton the affine representative with first column `(x,1)` has lower-right
stabilizer entry `-x`. Only these singletons can be lost in the character count.
-/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

private theorem conjugate_mem_iff_fixed {G : Type*} [Group G] (L : Subgroup G) (u g : G) :
    g⁻¹ * u * g ∈ L ↔ u • (g : G ⧸ L) = g := by
  rw [eq_comm, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, mul_assoc]

private theorem inertia_le_at_fixed {G U : Type*} [Group G] [CommGroup U]
    {L : Subgroup G} (π : L →* U) (J : Subgroup U) (u g : G) (hg : g⁻¹ * u * g ∈ L) :
    cycleInertia π u g ≤ J ↔ π ⟨_, hg⟩ ∈ J := by
  refine ⟨fun h ↦ h (mem_cycleInertia.mpr ⟨1, ⟨_, hg⟩, by rw [zpow_one], rfl⟩), ?_⟩
  intro h v hv
  obtain ⟨j, d, hd, rfl⟩ := mem_cycleInertia.mp hv
  have hpow : (g⁻¹ * u * g) ^ j = g⁻¹ * u ^ j * g := by
    simpa only [inv_inv] using (conj_zpow (i := j) (a := g⁻¹) (b := u))
  have he : d = (⟨_, hg⟩ : L) ^ j := Subtype.ext (hd.trans hpow.symm)
  rw [he, map_zpow]
  exact J.zpow_mem h j

omit [NeZero N] in
private theorem inertia_le_of_not_fixed (J : Subgroup (ZMod N)ˣ) (hJ : -1 ∈ J)
    (u g : SL(2, ℤ)) (p : ℕ) [Fact p.Prime] (hp : u ^ p = -1)
    (hn : u • (g : SL(2, ℤ) ⧸ Gamma0 N) ≠ g) :
    cycleInertia (Gamma0Map N).toHomUnits u g ≤ J := by
  let q : SL(2, ℤ) ⧸ Gamma0 N := g
  have hper : Function.minimalPeriod (u • ·) q = p := by
    apply Function.minimalPeriod_eq_prime _ hn
    change (u • ·)^[p] q = q
    rw [smul_iterate, hp]
    exact neg_one_smul_coset _ (neg_one_mem_Gamma0 N) q
  intro v hv
  obtain ⟨j, d, hd, rfl⟩ := mem_cycleInertia.mp hv
  have hfix : u ^ j • q = q := (conjugate_mem_iff_fixed _ _ _).mp (hd ▸ d.property)
  obtain ⟨n, rfl⟩ := (hper ▸ MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.mp hfix : (p : ℤ) ∣ j)
  let neg : Gamma0 N := ⟨-1, neg_one_mem_Gamma0 N⟩
  have he : d = neg ^ n := by
    apply Subtype.ext
    rw [hd, zpow_mul, zpow_natCast, hp]
    change g⁻¹ * (-1 : SL(2, ℤ)) ^ n * g = (-1 : SL(2, ℤ)) ^ n
    have h := conj_zpow (i := n) (a := g⁻¹) (b := (-1 : SL(2, ℤ)))
    simpa using h.symm
  have hneg : (Gamma0Map N).toHomUnits neg = -1 := by
    apply Units.ext
    simp [neg, Gamma0Map_apply]
  rw [he, map_zpow, hneg]
  exact J.zpow_mem hJ _

theorem affine_injective :
    Function.Injective (fun x : ZMod N ↦ (gamma0AffineRep N x : SL(2, ℤ) ⧸ Gamma0 N)) := by
  intro x y he
  obtain ⟨a, ha, hc⟩ := (gamma0_coset_eq_iff N _ _).mp he
  rw [(gamma0AffineRep_firstColumn N x).1, (gamma0AffineRep_firstColumn N y).1] at ha
  rw [(gamma0AffineRep_firstColumn N x).2, (gamma0AffineRep_firstColumn N y).2, mul_one] at hc
  simpa only [← hc, one_mul] using ha

theorem coset_eq_of_fixed_cycle {L : Subgroup SL(2, ℤ)} {u a b : SL(2, ℤ)}
    (hf : u • (a : SL(2, ℤ) ⧸ L) = a) (h : cycleClass L u a = cycleClass L u b) :
    (a : SL(2, ℤ) ⧸ L) = b := by
  obtain ⟨j, d, rfl⟩ := cycleClass_eq_iff.mp h
  have hfix : u ^ j • (a : SL(2, ℤ) ⧸ L) = a := MulAction.mem_fixedBy_zpow hf j
  change ((u ^ j * a : SL(2, ℤ)) : SL(2, ℤ) ⧸ L) = a at hfix
  exact hfix.symm.trans (QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact d.property))

private theorem elliptic_counts_of_inertia (K : CharacterKernel χ)
    (u : SL(2, ℤ)) (p : ℕ) [Fact p.Prime] (P : ZMod N → Prop)
    (hfix : ∀ g : SL(2, ℤ), u • (g : SL(2, ℤ) ⧸ Gamma0 N) = g ↔
      ∃ x, P x ∧ (g : SL(2, ℤ) ⧸ Gamma0 N) = gamma0AffineRep N x)
    (hperiod : ∀ q : SL(2, ℤ) ⧸ Gamma0 N, u ^ p • q = q)
    (hfree : ∀ g : SL(2, ℤ), u • (g : SL(2, ℤ) ⧸ Gamma0 N) ≠ g →
      cycleInertia (Gamma0Map N).toHomUnits u g ≤ χ.toUnitHom.ker)
    (hsingle : ∀ (x : ZMod N) (d : Gamma0 N),
      d.val = (gamma0AffineRep N x)⁻¹ * u * gamma0AffineRep N x →
      (χ.toUnitHom ((Gamma0Map N).toHomUnits d) = 1 ↔ K.contains x = true)) :
    p * Nat.card (cycles (Gamma0 N) u) =
        (Gamma0 N).index + (p - 1) * Nat.card {x // P x} ∧
      singularCycleCount u χ.toUnitHom.ker + Nat.card {x // P x ∧ K.contains x ≠ true} =
        Nat.card (cycles (Gamma0 N) u) := by
  classical
  let Γ := Gamma0 N
  let π := (Gamma0Map N).toHomUnits
  let J := χ.toUnitHom.ker
  let r := gamma0AffineRep N
  let admissible (c : cycles Γ u) := cycleInertia π u c.out.out ≤ J
  have hrep (x : ZMod N) (hx : P x) : u • (r x : SL(2, ℤ) ⧸ Γ) = r x :=
    (hfix _).mpr ⟨x, hx, rfl⟩
  have hr (x : ZMod N) (hx : P x) : admissible (cycleClass Γ u (r x)) ↔ K.contains x = true := by
    let g := r x
    have hg := (conjugate_mem_iff_fixed Γ u g).mpr (hrep x hx)
    let d : Γ := ⟨_, hg⟩
    change cycleInertia π u _ ≤ J ↔ _
    rw [cycleInertia_congr π (cycleClass_out (cycleClass Γ u g)), inertia_le_at_fixed π J u g hg]
    exact hsingle x d rfl
  let f (x : {x // P x}) : MulAction.fixedBy (SL(2, ℤ) ⧸ Γ) u :=
    ⟨r x, hrep x x.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun a b h ↦ Subtype.ext (affine_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨q, hq⟩
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨x, hx, hg⟩ := (hfix g).mp hq
      exact ⟨⟨x, hx⟩, Subtype.ext hg.symm⟩
  constructor
  · rw [Nat.card_eq_of_bijective _ hf]
    apply prime_mul_card_cyclic_orbits
    exact hperiod
  let b (x : {x // P x ∧ K.contains x ≠ true}) : {c // ¬ admissible c} :=
    ⟨cycleClass Γ u (r x), (hr x x.property.1).not.mpr x.property.2⟩
  have hb : Function.Bijective b := by
    constructor
    · intro x y h
      exact Subtype.ext (affine_injective (coset_eq_of_fixed_cycle (hrep x x.property.1)
        (congrArg Subtype.val h)))
    · rintro ⟨c, hc⟩
      let g := c.out.out
      have hf' : u • (g : SL(2, ℤ) ⧸ Γ) = g := by
        by_contra hn
        exact hc (hfree g hn)
      obtain ⟨x, hx, hg⟩ := (hfix g).mp hf'
      have hcx : cycleClass Γ u (r x) = c :=
        (congrArg (fun q : SL(2, ℤ) ⧸ Γ ↦ (⟦q⟧ : cycles Γ u)) hg.symm).trans (cycleClass_out c)
      exact ⟨⟨x, hx, (hr x hx).not.mp (hcx.symm ▸ hc)⟩, Subtype.ext hcx⟩
  rw [Nat.card_eq_of_bijective _ hb]
  exact Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl admissible))

private theorem elliptic_counts (K : CharacterKernel χ) (he : χ (-1) = 1)
    (u : SL(2, ℤ)) (p : ℕ) [Fact p.Prime] (hp : u ^ p = -1) (P : ZMod N → Prop)
    (hfix : ∀ g : SL(2, ℤ), u • (g : SL(2, ℤ) ⧸ Gamma0 N) = g ↔
      ∃ x, P x ∧ (g : SL(2, ℤ) ⧸ Gamma0 N) = gamma0AffineRep N x)
    (hd : ∀ x : ZMod N, let g := gamma0AffineRep N x
      ((g⁻¹ * u * g) 1 1 : ZMod N) = -x) :
    p * Nat.card (cycles (Gamma0 N) u) =
        (Gamma0 N).index + (p - 1) * Nat.card {x // P x} ∧
      singularCycleCount u χ.toUnitHom.ker + Nat.card {x // P x ∧ K.contains x ≠ true} =
        Nat.card (cycles (Gamma0 N) u) := by
  apply elliptic_counts_of_inertia K u p P hfix
  · intro q
    rw [hp]
    exact neg_one_smul_coset _ (neg_one_mem_Gamma0 N) q
  · exact fun g ↦ inertia_le_of_not_fixed _ (Units.ext he) u g p hp
  · intro x d h
    have hv : (((Gamma0Map N).toHomUnits d : (ZMod N)ˣ) : ZMod N) = -x := by
      change ((d.val 1 1 : ℤ) : ZMod N) = -x
      rw [h, hd]
    have hx := K.mem_iff (-((Gamma0Map N).toHomUnits d))
    rw [Units.val_neg, hv, neg_neg] at hx
    rw [Units.ext_iff, Units.val_one, MulChar.coe_toUnitHom, hv, ← neg_one_mul x,
      map_mul, he, one_mul, hx]

private theorem weighted_roots (P : ZMod N → Prop) [DecidablePred P] (t : ZMod N → Bool) (b : ℚ) :
    (∑ x ∈ Finset.univ.filter P, if t x then (1 : ℚ) else b) =
      Nat.card {x // P x} - (1 - b) * Nat.card {x // P x ∧ t x ≠ true} := by
  classical
  have hs (x : ZMod N) : (if t x then (1 : ℚ) else b) =
      1 - (1 - b) * (if t x ≠ true then 1 else 0) := by cases t x <;> simp
  simp_rw [hs]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_filter]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem two_mul_singularCycleCount (K : CharacterKernel χ) (he : χ (-1) = 1) :
    2 * (singularCycleCount S χ.toUnitHom.ker : ℚ) = indexTerm N + ellipticTwo K.contains := by
  have hp : S ^ 2 = (-1 : SL(2, ℤ)) := Subtype.ext (by simpa [sq] using S_mul_S_eq)
  obtain ⟨h₁, h₂⟩ := elliptic_counts K he S 2 hp _ (gamma0_S_fixed_affine_iff N) (fun x ↦ by
    simp [gamma0AffineRep, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, coe_S, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two])
  have hi : ((Gamma0 N).index : ℚ) = indexTerm N := CongruenceIndex.Gamma0_index' N
  rw [← hi, ellipticTwo, weighted_roots]
  have ha := congrArg (Nat.cast : ℕ → ℚ) h₁
  have hb := congrArg (Nat.cast : ℕ → ℚ) h₂
  push_cast at ha hb
  linarith only [ha, hb]

open P2MW.S_ModularCurve_six_mul_level_mul_finrank_parabolicHoms_Gamma_add_eq in
theorem three_mul_singularCycleCount (K : CharacterKernel χ) (he : χ (-1) = 1) :
    3 * (singularCycleCount (S * T) χ.toUnitHom.ker : ℚ) =
      indexTerm N + 2 * ellipticThree K.contains := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp := BettiPrincipal.ST_pow_three
  obtain ⟨h₁, h₂⟩ := elliptic_counts K he (S * T) 3 hp _ (gamma0_ST_fixed_affine_iff N) (fun x ↦ by
    simp [gamma0AffineRep, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, coe_S, coe_T, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two])
  have hi : ((Gamma0 N).index : ℚ) = indexTerm N := CongruenceIndex.Gamma0_index' N
  rw [← hi, ellipticThree, weighted_roots]
  have ha := congrArg (Nat.cast : ℕ → ℚ) h₁
  have hb := congrArg (Nat.cast : ℕ → ℚ) h₂
  push_cast at ha hb
  linarith only [ha, hb]

open P2MW.S_ModularCurve_six_mul_level_mul_finrank_parabolicHoms_Gamma_add_eq in
/-- The order-three lift `-ST` has cube one. Its fixed coset has character
value `χ(x)`, so it gives the cubic root sum even when `χ(-1) = -1`. -/
theorem three_mul_singularCycleCount_neg_ST (K : CharacterKernel χ) :
    3 * (singularCycleCount (-(S * T)) χ.toUnitHom.ker : ℚ) =
      indexTerm N + 2 * ellipticThree K.contains := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let u := -(S * T)
  have hp : u ^ 3 = (1 : SL(2, ℤ)) := by
    change (-(S * T)) ^ 3 = _
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, neg_sq, mul_neg,
      ← pow_succ, BettiPrincipal.ST_pow_three, neg_neg]
  have hu (q : SL(2, ℤ) ⧸ Gamma0 N) : u • q = (S * T) • q := by
    change (-(S * T)) • q = _
    rw [← neg_one_mul, mul_smul, neg_one_smul_coset _ (neg_one_mem_Gamma0 N)]
  obtain ⟨h₁, h₂⟩ := elliptic_counts_of_inertia K u 3 (fun x ↦ x ^ 2 + x + 1 = 0)
    (fun g ↦ by rw [hu]; exact gamma0_ST_fixed_affine_iff N g)
    (fun q ↦ by rw [hp, one_smul]) (fun g hn ↦ by
      let q : SL(2, ℤ) ⧸ Gamma0 N := g
      have hm : Function.minimalPeriod (u • ·) q = 3 := by
        apply Function.minimalPeriod_eq_prime _ hn
        change (u • ·)^[3] q = q
        rw [smul_iterate, hp]
        exact one_smul _ q
      intro v hv
      obtain ⟨j, d, hd, rfl⟩ := mem_cycleInertia.mp hv
      have hf : u ^ j • q = q := (conjugate_mem_iff_fixed _ _ _).mp (hd ▸ d.property)
      have hdvd := MulAction.zpow_smul_eq_iff_minimalPeriod_dvd.mp hf
      rw [hm] at hdvd
      obtain ⟨n, rfl⟩ := hdvd
      have hd' : d = 1 := Subtype.ext (by simpa [zpow_mul, hp] using hd)
      simp [hd']) (fun x d hd ↦ by
      have hv : (((Gamma0Map N).toHomUnits d : (ZMod N)ˣ) : ZMod N) = x := by
        change ((d.val 1 1 : ℤ) : ZMod N) = x
        rw [hd]
        simp [u, gamma0AffineRep, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two, coe_S, coe_T, coe_T_zpow]
      simpa only [Units.ext_iff, Units.val_one, MulChar.coe_toUnitHom, hv] using
        (K.mem_iff ((Gamma0Map N).toHomUnits d)).symm)
  have hi : ((Gamma0 N).index : ℚ) = indexTerm N := CongruenceIndex.Gamma0_index' N
  rw [← hi, ellipticThree, weighted_roots]
  have ha := congrArg (Nat.cast : ℕ → ℚ) h₁
  have hb := congrArg (Nat.cast : ℕ → ℚ) h₂
  push_cast at ha hb
  linarith only [ha, hb]

end WeightTwoCusps.CharacterDimension
