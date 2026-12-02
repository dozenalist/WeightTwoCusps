module

public import Dimension.Periods.Descent
public import Dimension.GroupTheory.EllipticRank
public import Dimension.GroupTheory.ParabolicRank
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-! # Computable weight-two genus from reduction modulo the level -/

@[expose] public section
open scoped MatrixGroups
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

abbrev reduction (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))

abbrev cycles {G : Type*} [Group G] (B : Subgroup G) (u : G) :=
  MulAction.orbitRel.Quotient (Subgroup.zpowers u) (G ⧸ B)

/-- Decide membership in a cyclic orbit using an explicit period of the generator. -/
@[instance_reducible] def cyclicOrbitDecidable {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (u : G) (m : ℕ) (hm : 0 < m) (hpow : u ^ m = 1) :
    DecidableRel (MulAction.orbitRel (Subgroup.zpowers u) X).r := fun x y ↦
  decidable_of_iff (∃ i : Fin m, u ^ (i : ℕ) • y = x) (by
    rw [MulAction.orbitRel_apply]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨⟨_, (Subgroup.zpowers u).pow_mem (Subgroup.mem_zpowers u) i.val⟩, hi⟩
    · rintro ⟨⟨v, hv⟩, he⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      have h0 := Int.emod_nonneg j (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos j (by exact_mod_cast hm : (0 : ℤ) < m)
      refine ⟨⟨(j % m).toNat, by omega⟩, ?_⟩
      have hperiod : u ^ (j % (m : ℤ)) = u ^ j := by
        nth_rw 2 [← Int.emod_add_mul_ediv j m]
        rw [zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, mul_one]
      rw [← zpow_natCast, Int.toNat_of_nonneg h0, hperiod]
      exact he)

/-- Number of cycles of left multiplication by `u` on the finite coset space. -/
def cycleCount {G : Type*} [Group G] [Fintype G] (B : Subgroup G) [DecidablePred (· ∈ B)]
    (u : G) (m : ℕ) (hm : 0 < m) (hpow : u ^ m = 1) : ℕ :=
  letI := cyclicOrbitDecidable (X := G ⧸ B) u m hm hpow
  Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers u) (G ⧸ B)))

theorem cycleCount_eq {G : Type*} [Group G] [Fintype G] (B : Subgroup G) [DecidablePred (· ∈ B)]
    (u : G) (m : ℕ) (hm : 0 < m) (hpow : u ^ m = 1) :
    cycleCount B u m hm hpow = Nat.card (cycles B u) := by
  letI := cyclicOrbitDecidable (X := G ⧸ B) u m hm hpow
  unfold cycleCount
  exact Nat.card_eq_fintype_card.symm

theorem s_period (N : ℕ) : reduction N ModularGroup.S ^ 4 = 1 := by
  have h : ModularGroup.S ^ 2 = (-1 : SL(2, ℤ)) := by
    apply Subtype.ext
    simpa [sq] using ModularGroup.S_mul_S_eq
  rw [← map_pow, show 4 = 2 * 2 from rfl, pow_mul, h, neg_one_sq, map_one]

theorem st_period (N : ℕ) : reduction N (ModularGroup.S * ModularGroup.T) ^ 6 = 1 := by
  rw [← map_pow, show 6 = 3 * 2 from rfl, pow_mul,
    P2MW.S_ModularCurve_six_mul_level_mul_finrank_parabolicHoms_Gamma_add_eq.BettiPrincipal.ST_pow_three,
    neg_one_sq, map_one]

theorem t_period (N : ℕ) : reduction N ModularGroup.T ^ N = 1 := by
  rw [← map_pow]
  exact Gamma_mem'.mp (by simpa using ModularGroup_T_pow_mem_Gamma (N : ℤ) N (dvd_refl _))

/-- Genus of the inverse image of a subgroup containing the reduction of `-I`.
The numerator is twice the genus. The cycles correspond to the two elliptic
generators and the cusp translation, respectively. -/
def genus {N : ℕ} [NeZero N] (B : Subgroup SL(2, ZMod N)) [DecidablePred (· ∈ B)] : ℕ :=
  (2 + Fintype.card (SL(2, ZMod N) ⧸ B) -
    (cycleCount B (reduction N ModularGroup.S) 4 (by decide) (s_period N) +
     cycleCount B (reduction N (ModularGroup.S * ModularGroup.T)) 6 (by decide) (st_period N) +
     cycleCount B (reduction N ModularGroup.T) N (NeZero.pos N) (t_period N))) / 2

theorem finrank_weightTwo_comap {N : ℕ} [NeZero N] (B : Subgroup SL(2, ZMod N))
    [DecidablePred (· ∈ B)] (hneg : reduction N (-1) ∈ B) :
    Module.finrank ℂ (CuspForm ((B.comap (reduction N) : Subgroup SL(2, ℤ))) 2) = genus B := by
  let Γ := B.comap (reduction N)
  have hΓ : Gamma N ≤ Γ := fun g hg ↦ by
    change reduction N g ∈ B
    rw [show reduction N g = 1 from Gamma_mem'.mp hg]
    exact B.one_mem
  letI : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ
  have hper := two_mul_finrank_cuspForms_eq_parabolicHoms_of_Gamma_le Γ (N * 2)
    (by have := NeZero.pos N; omega)
    ((Gamma_le_Gamma_of_dvd (Nat.dvd_mul_right N 2)).trans hΓ)
  have hpar := parabolicHoms_finrank_add_cusps Γ hneg
  have hell := finrank_rationalHom_add_elliptic_orbits Γ hneg
  have hsurj := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N)
  have hcycle (u : SL(2, ℤ)) : Nat.card (cycles B (reduction N u)) = Nat.card (cycles Γ u) :=
    (card_comap_cyclic_orbits (reduction N) hsurj B u).symm
  have hindex : Fintype.card (SL(2, ZMod N) ⧸ B) = Γ.index := by
    rw [show Γ.index = B.index from B.index_comap_of_surjective hsurj, Subgroup.index,
      Nat.card_eq_fintype_card]
  change Module.finrank ℂ (CuspForm Γ 2) = _
  unfold genus
  simp only [cycleCount_eq, hcycle, hindex]
  change Module.finrank ℚ _ + Nat.card (cycles Γ ModularGroup.T) = _ at hpar
  change Module.finrank ℚ (Additive Γ →+ ℚ) + Nat.card (cycles Γ ModularGroup.S) +
    Nat.card (cycles Γ (ModularGroup.S * ModularGroup.T)) = 1 + Γ.index at hell
  rw [← hper] at hpar
  omega

end WeightTwoCusps.CharacterDimension
