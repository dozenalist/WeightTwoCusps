module

public import Dimension.Character.FrickeSimpleZeros
public import Dimension.Character.FrickeFiberOrders
public import Dimension.Character.FrickeEllipticOrders

/-! # Elliptic remainder at a coset of Γ₀(N)

For a prime elliptic index, the downstairs local degree is the cycle length.
The residual Taylor coefficient therefore occurs exactly at fixed cosets. -/

@[expose] public noncomputable section
open AlgebraicCurve ModularCurve.LevelN CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups Pointwise IntermediateField
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
  (jK σHom fixedField_eq jAnalytic_smul)
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces

namespace WeightTwoCusps.CharacterDimension
variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]
local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E
local notation "M" => (12 * Fintype.card (ZMod N)ˣ : ℕ)
local notation "Q" => SL(2,ℤ) ⧸ Gamma0 N
attribute [local instance] gamma0FrickeField_finiteDimensional Classical.propDecidable

theorem gamma0Fricke_jFiberEquiv_mk (c : ℂ) (W : Place ℂ E) (d : SL(2,ℤ))
    (hW : 0 < W.ord (jK N E - algebraMap ℂ E c))
    (hd : ∀ g : SL(2,ℤ), frickeDeck N E g • W = W ↔ σHom N E g ∈ Subgroup.zpowers (σHom N E d))
    (g : SL(2,ℤ)) :
    (gamma0Fricke_jFiberEquiv N E c W d hW hd (cycleClass (Gamma0 N) d g)).val =
      (frickeDeck N E g⁻¹ • W).restrict L := by
  unfold gamma0Fricke_jFiberEquiv
  dsimp only
  generalize_proofs
  apply gamma0Fricke_placeOrbitEquiv_mk

private theorem fixed_iff_orbitCard_one (d : SL(2,ℤ)) (q : Q) :
    d • q = q ↔ Nat.card (MulAction.orbit (Subgroup.zpowers d) q) = 1 := by
  let _ := Fintype.ofFinite (MulAction.orbit (Subgroup.zpowers d) q)
  rw [Nat.card_eq_fintype_card, ← MulAction.mem_fixedPoints_iff_card_orbit_eq_one]
  constructor
  · intro h s
    obtain ⟨z,hz⟩ := s.property
    change (s : SL(2,ℤ)) • q = q
    rw [← hz]
    exact MulAction.mem_fixedBy_zpow h z
  · exact fun h ↦ h ⟨d,Subgroup.mem_zpowers d⟩

theorem fricke_elliptic_remainder_cycle {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (z : ℍ) (c : ℂ) (hc : jAnalytic z = c) (d : SL(2,ℤ)) (p : ℕ)
    (hp : p.Prime) (hpM : p ∣ M)
    (he : TauCeti.ModularGroup.ellipticOrder (Quotient.mk'' z) = p)
    (hW : (analyticPlace N E z).ord (jK N E - algebraMap ℂ E c) = p)
    (hd : ∀ u : SL(2,ℤ), frickeDeck N E u • analyticPlace N E z = analyticPlace N E z ↔
      σHom N E u ∈ Subgroup.zpowers (σHom N E d))
    (g : SL(2,ℤ)) :
    let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) M
    let v := (frickeDeck N E g⁻¹ • analyticPlace N E z).restrict L
    R v = if d • (g : Q) = g then ((M : ℤ) / p) *
      (TauCeti.orderOfVanishingAt A.val (g⁻¹ • z) % p) else 0 := by
  classical
  dsimp only
  let W := analyticPlace N E z
  let v := (frickeDeck N E g⁻¹ • W).restrict L
  have hpos : 0 < W.ord (jK N E - algebraMap ℂ E c) := hW ▸ (by exact_mod_cast hp.pos)
  have hchart : v = (analyticPlace N E (g⁻¹ • z)).restrict L :=
    congrArg (fun V : Place ℂ E ↦ V.restrict L) (fricke_analyticPlace_smul N E g⁻¹ z)
  have hv : 0 < v.ord (J - algebraMap ℂ L c) := by
    have h := (gamma0Fricke_jFiberEquiv N E c W d hpos hd (cycleClass (Gamma0 N) d g)).property
    rwa [gamma0Fricke_jFiberEquiv_mk] at h
  have hlen : v.ord (J - algebraMap ℂ L c) =
      (Nat.card (MulAction.orbit (Subgroup.zpowers d) (g : Q)) : ℤ) :=
    fricke_fiber_order_eq_cycle N E J (fixedField_eq N E) c W hpos d hd g
  have hone : v.ord (J - algebraMap ℂ L c) = 1 ↔ d • (g : Q) = g := by
    rw [hlen, ← Nat.cast_one (R := ℤ), Nat.cast_inj]
    exact (fixed_iff_orbitCard_one N d (g : Q)).symm
  have ho : v.ord (J - algebraMap ℂ L c) = 1 ∨ v.ord (J - algebraMap ℂ L c) = p := by
    have hdiv := gamma0Fricke_order_dvd_of_branch N E c p W hp.pos hW v hv
    generalize v.ord (J - algebraMap ℂ L c) = o at hdiv hv ⊢
    lift o to ℕ using hv.le
    exact_mod_cast hp.eq_one_or_self_of_dvd _ (by exact_mod_cast hdiv)
  have hq : (Quotient.mk'' (g⁻¹ • z) : MulAction.orbitRel.Quotient SL(2,ℤ) ℍ) = Quotient.mk'' z :=
    Quotient.sound' ⟨g⁻¹,rfl⟩
  have hscale (s : ℕ) (hs : 0 < s) (hdv : s ∣ M) (h : (s : ℤ)*v.ord (J - algebraMap ℂ L c) = p) := by
    apply fricke_interior_remainder N E A hA (g⁻¹ • z) s hs hdv
    rw [← hchart, jAnalytic_smul, hc, hq, he]
    exact h
  change divisorRemainder _ M v = _
  rw [hchart]
  by_cases hfix : d • (g : Q) = g
  · rw [ite_eq_left hfix]
    exact hscale p hp.pos hpM (by rw [hone.mpr hfix, mul_one])
  · rw [ite_eq_right hfix]
    have h := hscale 1 (by decide) (one_dvd _) (by simpa using ho.resolve_left (fun h ↦ hfix (hone.mp h)))
    simpa using h

end WeightTwoCusps.CharacterDimension

