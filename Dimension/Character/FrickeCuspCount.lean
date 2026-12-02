module

public import Dimension.Character.FrickeCuspStabilizer
public import Dimension.Character.FrickeModel
public import Dimension.Character.FrickePlacesOrders
public import Dimension.Gamma_0.CuspCount

/-! # Poles of j on X₀(N) and parabolic cosets -/

@[expose] public noncomputable section

open AlgebraicCurve ModularCurve.LevelN CongruenceSubgroup
open scoped MatrixGroups IntermediateField Pointwise
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]

local notation "L" => gamma0FrickeField N E
local notation "P" => cuspPlace N E
local notation "act" => frickeDeck N E

attribute [local instance] gamma0FrickeField_finiteDimensional

theorem finite_gamma0Deck : Finite ((σHom N E).comp (Gamma0 N).subtype).range := by
  have hf := finite_range N E
  apply Finite.of_injective (Subgroup.inclusion (show ((σHom N E).comp (Gamma0 N).subtype).range ≤
      (σHom N E).range from by rintro _ ⟨a,rfl⟩; exact ⟨a.val,rfl⟩))
  exact Subgroup.inclusion_injective _

theorem gamma0_restrict_frickeDeck (a : Gamma0 N) (W : Place ℂ E) :
    (act a.val • W).restrict L = W.restrict L := by
  apply Place.ext
  ext x
  rw [Place.restrict_toValuationSubring, Place.restrict_toValuationSubring,
    ValuationSubring.mem_comap, ValuationSubring.mem_comap, SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  have h := (IntermediateField.mem_fixedField_iff _ _).mp x.property
  change σHom N E a.val⁻¹ x.val ∈ _ ↔ x.val ∈ _
  rw [show σHom N E a.val⁻¹ x.val = x.val from h _ ⟨a⁻¹, rfl⟩]

theorem gamma0_restrict_eq_iff_deck (W V : Place ℂ E) :
    W.restrict L = V.restrict L ↔ ∃ a : Gamma0 N, act a.val • V = W := by
  constructor
  · intro h
    let H := ((σHom N E).comp (Gamma0 N).subtype).range
    let _ : Finite H := finite_gamma0Deck N E
    let _ : IsGalois L E := IsGalois.of_fixed_field E H
    obtain ⟨s,hs⟩ := Place.exists_algEquiv_smul_eq_of_restrict_eq V W h
    obtain ⟨u,hu⟩ := FixedPoints.toAlgAut_surjective H E s
    obtain ⟨a,ha⟩ := u.property
    have hσ : σHom N E a.val = s.restrictScalars ℂ := by
      refine ha.trans ?_
      exact AlgEquiv.ext (fun x ↦ DFunLike.congr_fun hu x)
    exact ⟨a, by change SemilinearAut.ofAlgAut (σHom N E a.val) • V = W; rw [hσ]; exact hs⟩
  · rintro ⟨a,rfl⟩
    exact gamma0_restrict_frickeDeck N E a V

def gamma0FrickeCuspAt (g : SL(2, ℤ)) : Place ℂ L := (act g⁻¹ • P).restrict L

theorem gamma0FrickeCuspAt_ord_neg (g : SL(2, ℤ)) :
    (gamma0FrickeCuspAt N E g).ord (gamma0FrickeJ N E) < 0 := by
  let W := act g⁻¹ • P
  have hj : act g⁻¹ • jK N E = jK N E := σHom_jK N E g⁻¹
  have ho : W.ord (jK N E) = (P).ord (jK N E) := by
    calc W.ord _ = W.ord (act g⁻¹ • jK N E) := congrArg W.ord hj.symm
         _ = _ := SemilinearAut.ord_smul _ _ _
  have hr := W.ord_restrict (F := L) (gamma0FrickeJ N E)
  change W.ord (jK N E) = _ at hr
  rw [ho] at hr
  have hn : W.ramificationIndex L > 0 := W.ramificationIndex_pos (F := L)
  change (W.restrict L).ord _ < 0
  exact neg_of_mul_neg_right (hr ▸ ord_jK_neg N E) (Int.natCast_nonneg _)

theorem gamma0FrickeCuspAt_covers (v : Place ℂ L) (hv : v.ord (gamma0FrickeJ N E) < 0) :
    ∃ g, gamma0FrickeCuspAt N E g = v := by
  let _ : CharZero L := IntermediateField.charZero _
  obtain ⟨W,hW⟩ := Place.exists_restrict_eq (M := E) v
  have hr := W.ord_restrict (F := L) (gamma0FrickeJ N E)
  rw [hW] at hr
  have hp : W.ord (jK N E) < 0 := hr ▸ mul_neg_of_pos_of_neg
    (by exact_mod_cast W.ramificationIndex_pos (F := L)) hv
  obtain ⟨g, hg⟩ := exists_cusp_frickePlace_of_ord_j_neg N E W hp
  refine ⟨g⁻¹, ?_⟩
  change (act (g⁻¹)⁻¹ • P).restrict L = v
  rw [inv_inv, show act g • P = W from hg, hW]

private theorem ker_mem_gamma0 {g : SL(2, ℤ)} (hg : g ∈ (σHom N E).ker) : g ∈ Gamma0 N := by
  rw [ker_σHom_eq] at hg
  exact Gamma0_mem.mpr
    (P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound.entry_10_eq_zero_of_mem_Gpm N hg)

/-- A cyclic full stabilizer identifies equal restricted places with the generator's
orbits on Γ₀ cosets. This applies equally at infinity and at elliptic points. -/
theorem gamma0Fricke_orbit_eq_iff (W : Place ℂ E) (d : SL(2, ℤ))
    (hs : ∀ y : SL(2, ℤ), act y • W = W ↔ σHom N E y ∈ Subgroup.zpowers (σHom N E d))
    (g h : SL(2, ℤ)) :
    (act g⁻¹ • W).restrict L = (act h⁻¹ • W).restrict L ↔
      (⟦(g : SL(2, ℤ) ⧸ Gamma0 N)⟧ :
        MulAction.orbitRel.Quotient (Subgroup.zpowers d) (SL(2, ℤ) ⧸ Gamma0 N)) = ⟦(h : SL(2, ℤ) ⧸ Gamma0 N)⟧ := by
  rw [gamma0_restrict_eq_iff_deck, Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨a,ha⟩
    have hf : act (g * a.val * h⁻¹) • W = W := by
      rw [map_mul, map_mul, mul_smul, mul_smul, ha, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp ((hs _).mp hf)
    let b := d ^ n * h
    have hk : b⁻¹ * (g * a.val) ∈ (σHom N E).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      change σHom N E (d ^ n * h) = _
      rw [map_mul, map_zpow, hn, map_mul, map_inv, inv_mul_cancel_right]
    have hbg : b⁻¹ * g ∈ Gamma0 N := by
      have := (Gamma0 N).mul_mem (ker_mem_gamma0 N E hk) ((Gamma0 N).inv_mem a.property)
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using this
    exact ⟨⟨d ^ n, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _⟩,
      (QuotientGroup.eq.mpr hbg : (b : SL(2, ℤ) ⧸ Gamma0 N) = g)⟩
  · rintro ⟨s,hs'⟩
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp s.property
    change ((s.val * h : SL(2, ℤ)) : SL(2, ℤ) ⧸ Gamma0 N) = g at hs'
    let a : Gamma0 N := ⟨g⁻¹ * (s.val * h), QuotientGroup.eq.mp hs'.symm⟩
    have hf : act s.val • W = W := (hs _).mpr (by
      rw [← hn, map_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) n)
    refine ⟨a, ?_⟩
    rw [← mul_smul, ← map_mul, show a.val * h⁻¹ = g⁻¹ * s.val by dsimp [a]; group,
      map_mul, mul_smul, hf]

theorem gamma0FrickeCuspAt_eq_iff (hb : -(P).ord (jK N E) ≤ (N : ℤ)) (g h : SL(2, ℤ)) :
    gamma0FrickeCuspAt N E g = gamma0FrickeCuspAt N E h ↔
      (⟦(g : SL(2, ℤ) ⧸ Gamma0 N)⟧ : subgroupCusps (Gamma0 N)) = ⟦(h : SL(2, ℤ) ⧸ Gamma0 N)⟧ :=
  gamma0Fricke_orbit_eq_iff N E P ModularGroup.T (fricke_fullCusp_inertia_of_bound N E hb).2 g h

/-- A complete locus of translates of a place with cyclic stabilizer is
parametrized by orbits of the generator on SL₂/Γ₀. -/
def gamma0Fricke_placeOrbitEquiv (W : Place ℂ E) (d : SL(2, ℤ))
    (hd : ∀ y : SL(2, ℤ), act y • W = W ↔ σHom N E y ∈ Subgroup.zpowers (σHom N E d))
    (locus : Place ℂ L → Prop)
    (hmem : ∀ g : SL(2, ℤ), locus ((act g⁻¹ • W).restrict L))
    (hsurj : ∀ v, locus v → ∃ g : SL(2, ℤ), (act g⁻¹ • W).restrict L = v) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers d) (SL(2, ℤ) ⧸ Gamma0 N) ≃ {v // locus v} := by
  let q : SL(2, ℤ) → MulAction.orbitRel.Quotient (Subgroup.zpowers d) (SL(2, ℤ) ⧸ Gamma0 N) :=
    fun g ↦ ⟦(g : SL(2, ℤ) ⧸ Gamma0 N)⟧
  let f (g : SL(2, ℤ)) : {v // locus v} := ⟨_, hmem g⟩
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    obtain ⟨g, rfl⟩ := Quotient.exists_rep w
    exact ⟨g, rfl⟩
  have hfq (g h : SL(2, ℤ)) : f g = f h ↔ q g = q h := by
    rw [Subtype.ext_iff]
    exact gamma0Fricke_orbit_eq_iff N E W d hd g h
  let s := Function.surjInv hq
  have hs : Function.RightInverse s q := Function.rightInverse_surjInv hq
  apply Equiv.ofBijective (f ∘ s)
  constructor
  · intro a b h
    exact (hs a).symm.trans (((hfq _ _).mp h).trans (hs b))
  · intro v
    obtain ⟨g,hg⟩ := hsurj v.val v.property
    exact ⟨q g, ((hfq _ _).mpr (hs (q g))).trans (Subtype.ext hg)⟩

theorem gamma0Fricke_placeOrbitEquiv_mk (W : Place ℂ E) (d : SL(2, ℤ))
    (hd : ∀ y : SL(2, ℤ), act y • W = W ↔ σHom N E y ∈ Subgroup.zpowers (σHom N E d))
    (locus : Place ℂ L → Prop)
    (hmem : ∀ g : SL(2, ℤ), locus ((act g⁻¹ • W).restrict L))
    (hsurj : ∀ v, locus v → ∃ g : SL(2, ℤ), (act g⁻¹ • W).restrict L = v) (g : SL(2, ℤ)) :
    (gamma0Fricke_placeOrbitEquiv N E W d hd locus hmem hsurj ⟦(g : SL(2, ℤ) ⧸ Gamma0 N)⟧).val =
      (act g⁻¹ • W).restrict L := by
  let q : SL(2, ℤ) → MulAction.orbitRel.Quotient (Subgroup.zpowers d) (SL(2, ℤ) ⧸ Gamma0 N) :=
    fun g ↦ ⟦(g : SL(2, ℤ) ⧸ Gamma0 N)⟧
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    obtain ⟨a, rfl⟩ := Quotient.exists_rep w
    exact ⟨a, rfl⟩
  change (act (Function.surjInv hq (q g))⁻¹ • W).restrict L = _
  exact (gamma0Fricke_orbit_eq_iff N E W d hd _ g).mpr (Function.rightInverse_surjInv hq (q g))

/-- Each pole of j on the fixed field corresponds to one translation orbit of Γ₀ cosets. -/
def gamma0FrickeCuspEquivOfBound (hb : -(P).ord (jK N E) ≤ (N : ℤ)) :
    subgroupCusps (Gamma0 N) ≃ {v : Place ℂ L // v.ord (gamma0FrickeJ N E) < 0} :=
  gamma0Fricke_placeOrbitEquiv N E P ModularGroup.T (fricke_fullCusp_inertia_of_bound N E hb).2
    _ (gamma0FrickeCuspAt_ord_neg N E) (gamma0FrickeCuspAt_covers N E)

theorem gamma0Fricke_poleCount_of_bound (hb : -(P).ord (jK N E) ≤ (N : ℤ)) :
    Nat.card {v : Place ℂ L // v.ord (gamma0FrickeJ N E) < 0} = gamma0CuspCount N :=
  (Nat.card_congr (gamma0FrickeCuspEquivOfBound N E hb).symm).trans
    (gamma0GeometricCuspCount_eq_cuspCount N)

/-- The pole in the width-N chart bounds its normalized order. -/
theorem fricke_cusp_pole_bound : -(P).ord (jK N E) ≤ (N : ℤ) := by
  obtain ⟨e, he, ho, _⟩ := exists_fricke_cusp_scale N E
  have hneg := ord_jK_neg N E
  change (P).ord (jK N E) < 0 at hneg
  nlinarith [mul_nonneg (show 0 ≤ (e : ℤ) - 1 by omega) (neg_nonneg.mpr hneg.le)]

theorem fricke_cusp_pole_order : (P).ord (jK N E) = -(N : ℤ) :=
  (fricke_fullCusp_inertia_of_bound N E (fricke_cusp_pole_bound N E)).1

/-- The canonical bijection sending a parabolic coset to its q-expansion place. -/
def gamma0FrickeCuspEquiv :
    subgroupCusps (Gamma0 N) ≃ {v : Place ℂ L // v.ord (gamma0FrickeJ N E) < 0} :=
  gamma0FrickeCuspEquivOfBound N E (fricke_cusp_pole_bound N E)

/-- The poles of j in the Γ₀ fixed field are counted by the arithmetic cusp sum. -/
theorem gamma0Fricke_poleCount :
    Nat.card {v : Place ℂ L // v.ord (gamma0FrickeJ N E) < 0} = gamma0CuspCount N :=
  gamma0Fricke_poleCount_of_bound N E (fricke_cusp_pole_bound N E)

end WeightTwoCusps.CharacterDimension

