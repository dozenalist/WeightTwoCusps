module

public import Dimension.Character.FrickePlacesInterior
public import Dimension.Character.FrickePlacesOrders
public import Dimension.Character.FrickePoleDivisor
import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus
import Mathlib.Tactic

/-! # Local holomorphy and cuspidality from the floor-divisor condition -/

@[expose] public noncomputable section

open AlgebraicCurve UpperHalfPlane ModularCurve.LevelN TauCeti Filter
open scoped MatrixGroups ModularForm Manifold Topology
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]

local notation "L" => gamma0FrickeField N E
local notation "n" => Fintype.card (ZMod N)ˣ
local notation "M" => (12*n : ℕ)

attribute [local instance] gamma0FrickeField_finiteDimensional

/-- Test a downstairs divisor section on any place of the full-level cover. -/
theorem fricke_section_cover_orders {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) {x : L} (hx : x ≠ 0)
    (hm : x ∈ LSpace (characterSectionDivisor E A hA)) (W : Place ℂ E) :
    let o := (M : ℤ) * W.ord x.val + W.ord (frickeCharacterPower E A).val
    (0 ≤ W.ord (jK N E) → 0 ≤ o) ∧ (W.ord (jK N E) < 0 → ((k*n : ℕ) : ℤ) * W.ord (jK N E) < o) := by
  have hn : 0 < M := Nat.mul_pos (by decide) Fintype.card_pos
  have hH := frickeCharacterPower_ne_zero E A hA
  have hy := (mem_divisorFloor_iff hn _ _ hH (ordDivisor_apply _ _) x).mp hm
  let y := x^M * frickeCharacterPower E A
  have hy₀ : y ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) hH
  have hv := (mem_cuspPoleBound_iff hy₀ (gamma0FrickeJ_transcendental N E).ne_zero (k*n)).mp hy (W.restrict L)
  have hr : 0 < (W.ramificationIndex (F := L) : ℤ) := by exact_mod_cast W.ramificationIndex_pos (F := L)
  have hY : W.ord y.val = (M : ℤ) * W.ord x.val + W.ord (frickeCharacterPower E A).val := by
    change W.ord (x.val^M * (frickeCharacterPower E A).val) = _
    have hx' : x.val ≠ 0 := fun h ↦ hx (Subtype.ext h)
    have hH' : (frickeCharacterPower E A).val ≠ 0 := fun h ↦ hH (Subtype.ext h)
    rw [W.ord_mul (pow_ne_zero _ hx') hH', ← zpow_natCast, W.ord_zpow]
  dsimp only
  rw [← hY]
  have hj := W.ord_restrict (gamma0FrickeJ N E)
  have hs := W.ord_restrict y
  change W.ord (jK N E) = _ at hj
  change W.ord y.val = _ at hs
  change (0 ≤ W.ord (jK N E) → 0 ≤ W.ord y.val) ∧ _
  rw [hj, hs]
  constructor
  · intro h; exact mul_nonneg hr.le (hv.1 ((mul_nonneg_iff_of_pos_left hr).mp h))
  · intro h
    have h' := hv.2 (neg_of_mul_neg_right h hr.le)
    rw [mul_left_comm]
    exact (mul_lt_mul_iff_right₀ hr).mpr h'

private theorem int_order_of_chart {G : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hG₀ : G ≠ 0) (τ : ℍ) :
    ∃ a : ℕ, analyticOrderAt (G ∘ ofComplex) (τ : ℂ) = a ∧ orderOfVanishingAt G τ = a := by
  have hfin : analyticOrderAt (G ∘ ofComplex) (τ : ℂ) ≠ ⊤ := by
    intro ht
    have hz := (continuous_coe.continuousAt (x := τ)).tendsto.eventually (analyticOrderAt_eq_top.mp ht)
    have hv : ∀ᶠ z in 𝓝 τ, G z = 0 := by simpa only [Function.comp_apply, ofComplex_apply] using hz
    exact hG₀ (UpperHalfPlane.eq_zero_of_frequently hG (hv.filter_mono nhdsWithin_le_nhds).frequently)
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨a,ha.symm,?_⟩
  rw [orderOfVanishingAt_def, (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hG τ.im_pos).meromorphicOrderAt_eq,
    ← ha, ENat.map_natCast]
  rfl

private theorem charRatio_ord_eq {w : ℕ} {ψ : DirichletCharacter ℂ N}
    (P Q : modFormCharSpace (w : ℤ) ψ.toUnitHom) (hP : P ≠ 0) (hQ : Q ≠ 0) (W : Place ℂ E) :
    (M : ℤ) * W.ord (frickeRatioMap E Q hQ P).val + W.ord (frickeCharacterPower E Q).val =
      W.ord (frickeCharacterPower E P).val := by
  have hx : (frickeRatioMap E Q hQ P).val ≠ 0 := fun h ↦
    hP (frickeRatioMap_injective E Q hQ ((Subtype.ext h).trans (map_zero _).symm))
  have hq : (frickeCharacterPower E Q).val ≠ 0 := fun h ↦ frickeCharacterPower_ne_zero E Q hQ (Subtype.ext h)
  have h := congrArg (fun t : L ↦ W.ord t.val) (frickeRatioMap_pow_mul E Q P hQ)
  change W.ord ((frickeRatioMap E Q hQ P).val^M * (frickeCharacterPower E Q).val) = _ at h
  rwa [W.ord_mul (pow_ne_zero _ hx) hq, ← zpow_natCast, W.ord_zpow] at h

/-- Membership of P/Q in the character section divisor forces both cancellation
of the interior zeros of Q and one additional zero in every slash cusp chart. -/
theorem fricke_inverse_local_orders {k w : ℕ} {χ ψ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (P Q : modFormCharSpace (w : ℤ) ψ.toUnitHom) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hm : frickeRatioMap E Q hQ P ∈ LSpace (characterSectionDivisor E A hA)) :
    let U := A.val.mul P.val
    (∀ τ : ℍ, analyticOrderAt (⇑Q.val ∘ ofComplex) (τ : ℂ) ≤ analyticOrderAt (⇑U ∘ ofComplex) (τ : ℂ)) ∧
    (∀ γ : SL(2, ℤ), analyticOrderAt (cuspFunction N (⇑Q.val ∣[(w : ℤ)] γ)) 0 <
      analyticOrderAt (cuspFunction N (⇑U ∣[(k : ℤ) + w] γ)) 0) := by
  let x := frickeRatioMap E Q hQ P
  have hx : x ≠ 0 := fun h ↦ hP (frickeRatioMap_injective E Q hQ (h.trans (map_zero _).symm))
  have hf {r : ℕ} {α : DirichletCharacter ℂ N} (F : modFormCharSpace (r : ℤ) α.toUnitHom) (hn : F ≠ 0) :
      (⇑F.val : ℍ → ℂ) ≠ 0 := fun h ↦ hn (Subtype.ext (DFunLike.coe_injective h))
  have hu : (⇑(A.val.mul P.val) : ℍ → ℂ) ≠ 0 := by
    rw [ModularForm.coe_mul]
    exact fun h ↦ ((UpperHalfPlane.mul_eq_zero_iff A.val.holo' P.val.holo').mp h).elim (hf A hA) (hf P hP)
  have hmpos : 0 < (M : ℤ) := by exact_mod_cast Nat.mul_pos (by decide : 0 < 12) Fintype.card_pos
  constructor
  · intro τ
    let W := analyticPlace N E τ
    have hfinite : 0 ≤ W.ord (jK N E) :=
      P2MW.S_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus.AlgebraicCurve.RegularDifferentialsFinrank.ord_nonneg_of_mem_valuationSubring
        W (algebraMap_mem_analyticPlace N E τ (jGen N))
    have h := (fricke_section_cover_orders E A hA hx hm W).1 hfinite
    have hr := charRatio_ord_eq E P Q hP hQ W
    obtain ⟨e, he, _, ho⟩ := exists_fricke_character_interior_scale N E τ
    have hlin : (e : ℤ) * ((M : ℤ) * W.ord x.val + W.ord (frickeCharacterPower E A).val) =
        (M : ℤ) * (orderOfVanishingAt A.val τ + orderOfVanishingAt P.val τ - orderOfVanishingAt Q.val τ) := by
      linear_combination (e : ℤ)*hr + ho A hA + ho P hP - ho Q hQ
    have hp := mul_nonneg (Nat.cast_nonneg e : 0 ≤ (e : ℤ)) h
    rw [hlin] at hp
    have hle := nonneg_of_mul_nonneg_right hp hmpos
    obtain ⟨q,hqa,hqv⟩ := int_order_of_chart (G := (⇑Q.val : ℍ → ℂ)) Q.val.holo' (hf Q hQ) τ
    obtain ⟨u,hua,huv⟩ := int_order_of_chart (G := (⇑(A.val.mul P.val) : ℍ → ℂ)) (A.val.mul P.val).holo' hu τ
    rw [ModularForm.coe_mul, orderOfVanishingAt_mul (f := (⇑A.val : ℍ → ℂ)) (g := (⇑P.val : ℍ → ℂ))
      A.val.holo' P.val.holo' (hf A hA) (hf P hP)] at huv
    rw [hqa, hua]
    exact_mod_cast (show q ≤ u by omega)
  · intro γ
    let W := SemilinearAut.ofAlgAut (σHom N E γ) • cuspPlace N E
    have hj : W.ord (jK N E) < 0 := by
      change (SemilinearAut.ofAlgAut (σHom N E γ) • cuspPlace N E).ord _ < 0
      rw [fricke_deck_order, σHom_jK]
      exact ord_jK_neg N E
    have h := (fricke_section_cover_orders E A hA hx hm W).2 hj
    have hr := charRatio_ord_eq E P Q hP hQ W
    let g {r : ℕ} {α : DirichletCharacter ℂ N} (F : modFormCharSpace (r : ℤ) α.toUnitHom) : ℍ → ℂ :=
      ⇑F.val ∣[(r : ℤ)] γ
    have hg {r : ℕ} {α : DirichletCharacter ℂ N} (F : modFormCharSpace (r : ℤ) α.toUnitHom) :
        Good N (g F) := ⟨gamma1_slash_periodic F.val γ, F.val.holo'.slash _ _, ModularFormClass.bdd_at_infty_slash F.val γ⟩
    have hg₀ {r : ℕ} {α : DirichletCharacter ℂ N} (F : modFormCharSpace (r : ℤ) α.toUnitHom) (hn : F ≠ 0) :
        g F ≠ 0 := (SlashAction.slash_eq_zero_iff _ _ _).not.mpr (hf F hn)
    have hlin : (N : ℤ) * ((M : ℤ) * W.ord x.val + W.ord (frickeCharacterPower E A).val -
        ((k*n : ℕ) : ℤ)*W.ord (jK N E)) =
        (-W.ord (jK N E) * (M : ℤ)) * ((ordB N (g A) : ℤ) + ordB N (g P) - ordB N (g Q)) := by
      linear_combination (N : ℤ)*hr + frickeCharacterPower_cusp_order N E A hA γ +
        frickeCharacterPower_cusp_order N E P hP γ - frickeCharacterPower_cusp_order N E Q hQ γ
    have hp := mul_pos (show 0 < (N : ℤ) by exact_mod_cast NeZero.pos N) (sub_pos.mpr h)
    rw [hlin] at hp
    have hlt := pos_of_mul_pos_right hp (mul_pos (neg_pos.mpr hj) hmpos).le
    have hprod : ((A.val.mul P.val : _) : ℍ → ℂ) ∣[(k : ℤ)+w] γ = g A * g P := by
      rw [ModularForm.coe_mul, ModularForm.mul_slash_SL2]
    rw [hprod, ← ordB_cast (hg Q) (castN_pos N) (hg₀ Q hQ), ← ordB_cast ((hg A).mul (hg P)) (castN_pos N)
      (fun hz ↦ ((UpperHalfPlane.mul_eq_zero_iff (hg A).mdiff (hg P).mdiff).mp hz).elim (hg₀ A hA) (hg₀ P hP)),
      ordB_mul (castN_pos N) (hg A) (hg P) (hg₀ A hA) (hg₀ P hP)]
    exact_mod_cast (show ordB N (g Q) < ordB N (g A) + ordB N (g P) by omega)

end WeightTwoCusps.CharacterDimension

