module

public import Dimension.Character.FrickeEllipticLocal
public import Dimension.Character.FrickeEllipticReindex

/-! # Elliptic fibres as sums over affine roots -/

@[expose] public noncomputable section
open AlgebraicCurve ModularCurve.LevelN CongruenceSubgroup UpperHalfPlane ModularGroup
open scoped MatrixGroups Pointwise IntermediateField
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
  (jK σHom)
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound
  (rho coe_rho jAnalytic_I jAnalytic_rho)

namespace WeightTwoCusps.CharacterDimension
variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]
local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E
local notation "M" => (12 * Fintype.card (ZMod N)ˣ : ℕ)
local notation "Q" => SL(2,ℤ) ⧸ Gamma0 N

theorem fricke_elliptic_remainder_sum {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (z : ℍ) (c : ℂ) (hc : jAnalytic z = c) (d : SL(2,ℤ)) (p : ℕ)
    (hp : p.Prime) (hpM : p ∣ M)
    (he : TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' z) = p)
    (hW : (analyticPlace N E z).ord (jK N E - algebraMap ℂ E c) = p)
    (hd : ∀ u : SL(2,ℤ), frickeDeck N E u • analyticPlace N E z = analyticPlace N E z ↔
      σHom N E u ∈ Subgroup.zpowers (σHom N E d))
    (P : ZMod N → Prop) [DecidablePred P]
    (hfixed : ∀ g : SL(2,ℤ), d • (g : Q) = g ↔ ∃ x, P x ∧ (g : Q) = gamma0AffineRep N x) :
    let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) M
    (∑ᶠ v : {v : Place ℂ L // 0 < v.ord (J - algebraMap ℂ L c)}, R v.val) =
      ((M : ℤ) / p) * ∑ x ∈ Finset.univ.filter P, ((affineTaylorOrder A z x % p : ℕ) : ℤ) := by
  classical
  intro R
  let W := analyticPlace N E z
  have hpos : 0 < W.ord (jK N E - algebraMap ℂ E c) := hW ▸ (by exact_mod_cast hp.pos)
  let e := gamma0Fricke_jFiberEquiv N E c W d hpos hd
  let w (q : cycles (Gamma0 N) d) : ℤ := R (e q).val
  have hw (g : SL(2,ℤ)) : w (cycleClass (Gamma0 N) d g) =
      if d • (g : Q) = g then ((M : ℤ) / p) *
        (TauCeti.orderOfVanishingAt A.val (g⁻¹ • z) % p) else 0 := by
    change R (gamma0Fricke_jFiberEquiv N E c W d hpos hd _).val = _
    rw [gamma0Fricke_jFiberEquiv_mk]
    exact fricke_elliptic_remainder_cycle N E A hA z c hc d p hp hpM he hW hd g
  calc
    _ = ∑ᶠ q, w q := (finsum_comp_equiv e).symm
    _ = ∑ x ∈ Finset.univ.filter P, w (cycleClass (Gamma0 N) d (gamma0AffineRep N x)) :=
      finsum_elliptic_cycles_eq_affine_sum N d P w hfixed fun g hg ↦ by rw [hw, ite_eq_right hg]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [hw, ite_eq_left ((hfixed _).mpr ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩), ← affineTaylorOrder_eq,
        Int.natCast_mod]

/-- The integer remainder sum in the fibre above 1728. -/
theorem fricke_S_remainder_sum (hN : 2 ≤ N) {k : ℕ} {χ : DirichletCharacter ℂ N}
    [Fintype {v : Place ℂ L // 0 < v.ord (J - algebraMap ℂ L 1728)}]
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) M
    (∑ v : {v : Place ℂ L // 0 < v.ord (J - algebraMap ℂ L 1728)}, R v.val) =
      ((M : ℤ) / 2) * ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ x^2+1=0),
        ((affineTaylorOrder A I x % 2 : ℕ) : ℤ) := by
  let h := fricke_I_inertia N E hN
  simpa only [finsum_eq_sum_of_fintype, Nat.cast_ofNat] using
    fricke_elliptic_remainder_sum N E A hA I 1728 jAnalytic_I S 2 Nat.prime_two
      (dvd_mul_of_dvd_left (by decide : 2 ∣ 12) _) TauCeti.ModularGroup.ellipticOrder_I h.1 h.2
      (fun x : ZMod N ↦ x^2+1=0) (gamma0_S_fixed_affine_iff N)

/-- The integer remainder sum in the fibre above zero. -/
theorem fricke_ST_remainder_sum (hN : 2 ≤ N) {k : ℕ} {χ : DirichletCharacter ℂ N}
    [Fintype {v : Place ℂ L // 0 < v.ord J}]
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) M
    (∑ v : {v : Place ℂ L // 0 < v.ord J}, R v.val) =
      ((M : ℤ) / 3) * ∑ x ∈ Finset.univ.filter (fun x : ZMod N ↦ x^2+x+1=0),
        ((affineTaylorOrder A rho x % 3 : ℕ) : ℤ) := by
  let h := fricke_rho_inertia N E hN
  have hr : rho = UpperHalfPlane.ρ := by
    apply UpperHalfPlane.ext
    rw [coe_rho]
    apply Complex.ext <;> norm_num [UpperHalfPlane.ρ]
  intro R
  let total (j : L) := ∑ᶠ v : {v : Place ℂ L // 0 < v.ord j}, R v.val
  have hs := fricke_elliptic_remainder_sum N E A hA rho 0 jAnalytic_rho (S*T) 3 Nat.prime_three
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 12) _) (by rw [hr, TauCeti.ModularGroup.ellipticOrder_ρ])
      (by simpa using h.1) h.2 (fun x : ZMod N ↦ x^2+x+1=0) (gamma0_ST_fixed_affine_iff N)
  change total (J - algebraMap ℂ L 0) = _ at hs
  rw [map_zero, sub_zero] at hs
  simpa only [total, finsum_eq_sum_of_fintype, Nat.cast_ofNat] using hs

end WeightTwoCusps.CharacterDimension

