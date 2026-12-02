module

public import Dimension.Character.Genus
public import Dimension.Character.Inversion

/-! # Lifting cyclic orbits through intermediate congruence subgroups

Above the orbit of `g Γ`, the lifts to an intermediate level are indexed by the
quotient of the diamond group by the level subgroup and the image of the stabilizer.
Finite abelian duality counts this quotient by characters trivial on both subgroups.
-/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

section Lifts

variable {G U : Type*} [Group G] [CommGroup U] {Γ : Subgroup G}

abbrev cycleClass (L : Subgroup G) (u g : G) : cycles L u := ⟦(g : G ⧸ L)⟧

theorem cycleClass_eq_iff {L : Subgroup G} {u a b : G} :
    cycleClass L u a = cycleClass L u b ↔ ∃ (j : ℤ) (h : L), b = u ^ j * a * h := by
  rw [eq_comm, cycleClass, cycleClass, Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨⟨_, ⟨j, rfl⟩⟩, he⟩
    change ((u ^ j * a : G) : G ⧸ L) = b at he
    exact ⟨j, ⟨_, QuotientGroup.eq.mp he⟩, (mul_inv_cancel_left _ _).symm⟩
  · rintro ⟨j, h, rfl⟩
    refine ⟨⟨u ^ j, Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _⟩, ?_⟩
    change ((u ^ j * a : G) : G ⧸ L) = ↑(u ^ j * a * h)
    exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact h.property)

theorem cycleClass_out {L : Subgroup G} {u : G} (c : cycles L u) :
    cycleClass L u c.out.out = c := by
  change Quotient.mk _ (Quotient.mk'' c.out.out) = c
  rw [Quotient.out_eq', Quotient.out_eq]

/-- Diamond images of the powers of `u` that fix the coset `g Γ`. -/
def cycleInertia (π : Γ →* U) (u g : G) : Subgroup U :=
  ((Subgroup.zpowers u).comap ((MulAut.conj g).toMonoidHom.comp Γ.subtype)).map π

theorem mem_cycleInertia {π : Γ →* U} {u g : G} {v : U} :
    v ∈ cycleInertia π u g ↔ ∃ (j : ℤ) (d : Γ), (d : G) = g⁻¹ * u ^ j * g ∧ π d = v := by
  constructor
  · rintro ⟨d, ⟨j, hj⟩, hd⟩
    change u ^ j = g * (d : G) * g⁻¹ at hj
    exact ⟨j, d, by rw [hj]; group, hd⟩
  · rintro ⟨j, d, hd, rfl⟩
    refine ⟨d, ⟨j, ?_⟩, rfl⟩
    change u ^ j = g * (d : G) * g⁻¹
    rw [hd]
    group

theorem cycleInertia_congr (π : Γ →* U) {u a b : G}
    (h : cycleClass Γ u a = cycleClass Γ u b) : cycleInertia π u a = cycleInertia π u b := by
  suffices step : ∀ {a b : G}, cycleClass Γ u a = cycleClass Γ u b →
      cycleInertia π u a ≤ cycleInertia π u b from le_antisymm (step h) (step h.symm)
  intro a b hab v hv
  obtain ⟨j, t, rfl⟩ := cycleClass_eq_iff.mp hab
  obtain ⟨k, d, hd, rfl⟩ := mem_cycleInertia.mp hv
  refine mem_cycleInertia.mpr ⟨k, t⁻¹ * d * t, ?_, by simp [mul_comm]⟩
  change (t : G)⁻¹ * (d : G) * t = _
  rw [hd]
  group

private def projectCycles {L : Subgroup G} (_h : L ≤ Γ) (u : G) (c : cycles L u) : cycles Γ u :=
  cycleClass Γ u c.out.out

private theorem projectCycles_mk {L : Subgroup G} (h : L ≤ Γ) (u g : G) :
    projectCycles h u (cycleClass L u g) = cycleClass Γ u g := by
  obtain ⟨j, t, ht⟩ := cycleClass_eq_iff.mp (cycleClass_out (cycleClass L u g))
  exact cycleClass_eq_iff.mpr ⟨j, ⟨_, h t.property⟩, ht⟩

variable (π : Γ →* U) (H : Subgroup U)

private abbrev intermediate := (H.comap π).map Γ.subtype

private theorem intermediate_le : intermediate π H ≤ Γ := fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.property

private theorem lift_eq_iff (u g : G) (a b : Γ) :
    cycleClass (intermediate π H) u (g * a) = cycleClass (intermediate π H) u (g * b) ↔
      (π a : U ⧸ cycleInertia π u g ⊔ H) = π b := by
  rw [cycleClass_eq_iff, QuotientGroup.eq, Subgroup.mem_sup]
  constructor
  · rintro ⟨j, ⟨_, ⟨h, hh, rfl⟩⟩, he⟩
    let d := b * h⁻¹ * a⁻¹
    have hd : (d : G) = g⁻¹ * u ^ j * g := by
      change (b : G) * (h : G)⁻¹ * (a : G)⁻¹ = _
      have := congrArg (fun x : G ↦ g⁻¹ * x * (h : G)⁻¹ * (a : G)⁻¹) he
      simpa [mul_assoc] using this
    refine ⟨π d, mem_cycleInertia.mpr ⟨j, d, hd, rfl⟩, π h, hh, ?_⟩
    calc
      π d * π h = ((π h)⁻¹ * π h) * ((π a)⁻¹ * π b) := by simp only [d, map_mul, map_inv]; ac_rfl
      _ = _ := by simp
  · rintro ⟨_, hv, w, hw, he⟩
    obtain ⟨j, d, hd, rfl⟩ := mem_cycleInertia.mp hv
    let h := a⁻¹ * d⁻¹ * b
    have hh : π h = w := by
      simp only [h, map_mul, map_inv]
      rw [← mul_left_cancel_iff (a := π d)]
      rw [he, mul_left_comm]
      simp [mul_assoc]
    refine ⟨j, ⟨h, ⟨h, (show π h ∈ H from hh.symm ▸ hw), rfl⟩⟩, ?_⟩
    change g * (b : G) = u ^ j * (g * (a : G)) * ((a : G)⁻¹ * (d : G)⁻¹ * (b : G))
    rw [hd]
    group

/-- The number of lifts of a single orbit is an index in the diamond group. -/
private theorem card_cycleFiber (hπ : Function.Surjective π) (u g : G) :
    Nat.card {c // projectCycles (intermediate_le π H) u c = cycleClass Γ u g} =
      (cycleInertia π u g ⊔ H).index := by
  let L := intermediate π H
  let p := projectCycles (intermediate_le π H) u
  let F := {c : cycles L u // p c = cycleClass Γ u g}
  let f (a : Γ) : F := ⟨cycleClass L u (g * a), (projectCycles_mk _ _ _).trans
    (cycleClass_eq_iff.mpr ⟨0, a⁻¹, by simp⟩)⟩
  have hf : Function.Surjective f := by
    rintro ⟨c, hc⟩
    obtain ⟨j, a, ha⟩ := cycleClass_eq_iff.mp hc.symm
    refine ⟨a, Subtype.ext ((cycleClass_eq_iff.mpr ⟨j, 1, ?_⟩).trans (cycleClass_out c))⟩
    simpa [mul_assoc] using ha
  let q (a : Γ) : U ⧸ cycleInertia π u g ⊔ H := π a
  have hq : Function.Surjective q := QuotientGroup.mk_surjective.comp hπ
  have he (a b : Γ) : f a = f b ↔ q a = q b := Subtype.ext_iff.trans (lift_eq_iff π H u g a b)
  let e (x : U ⧸ cycleInertia π u g ⊔ H) := f (Function.surjInv hq x)
  have hcomp (a : Γ) : e (q a) = f a := (he _ _).mpr (Function.surjInv_eq hq _)
  symm
  apply Nat.card_eq_of_bijective e
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := hq x
    obtain ⟨b, rfl⟩ := hq y
    exact (he a b).mp (by simpa only [hcomp] using h)
  · intro x
    obtain ⟨a, rfl⟩ := hf x
    exact ⟨q a, hcomp a⟩

/-- Sum the local indices over the cycles at the base level. -/
theorem card_cycles_intermediate (hπ : Function.Surjective π) (u : G)
    [Fintype (cycles Γ u)] [Finite (cycles ((H.comap π).map Γ.subtype) u)] :
    Nat.card (cycles ((H.comap π).map Γ.subtype) u) =
      ∑ c : cycles Γ u, (cycleInertia π u c.out.out ⊔ H).index := by
  classical
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (projectCycles (intermediate_le π H) u)),
    Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro c _
  have h := card_cycleFiber π H hπ u c.out.out
  rwa [cycleClass_out] at h

end Lifts

variable {N : ℕ} [NeZero N]

/-- Base-level cycles whose stabilizer acts trivially under a given character. -/
def singularCycleCount (u : SL(2, ℤ)) (J : Subgroup (ZMod N)ˣ) : ℕ :=
  Nat.card {c : cycles (Gamma0 N) u // cycleInertia (Gamma0Map N).toHomUnits u c.out.out ≤ J}

open Classical in
theorem card_chars_trivialOn (H : Subgroup (ZMod N)ˣ) :
    Fintype.card {β : (ZMod N)ˣ →* ℂˣ // H ≤ β.ker} = H.index := by
  have h := fixedSum_one H
  simpa only [fixedSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Int.natCast_inj] using h

open Classical in
/-- Each intermediate-level cycle contributes once for each character of its
fiber quotient. This applies to both elliptic generators and cusp translation. -/
theorem card_cycles_gammaH (H : Subgroup (ZMod N)ˣ) (u : SL(2, ℤ)) :
    Nat.card (cycles (gammaH H) u) =
      ∑ β : {β : (ZMod N)ˣ →* ℂˣ // H ≤ β.ker}, singularCycleCount u β.val.ker := by
  let C := cycles (Gamma0 N) u
  let : Fintype C := Fintype.ofFinite _
  let : Finite (cycles (((H.comap (Gamma0Map N).toHomUnits).map (Gamma0 N).subtype)) u) :=
    inferInstanceAs (Finite (cycles (gammaH H) u))
  let D (c : C) := cycleInertia (Gamma0Map N).toHomUnits u c.out.out
  have hcount (c : C) : (D c ⊔ H).index =
      ∑ β : {β : (ZMod N)ˣ →* ℂˣ // H ≤ β.ker}, if D c ≤ β.val.ker then 1 else 0 := by
    let e : {β : (ZMod N)ˣ →* ℂˣ // D c ⊔ H ≤ β.ker} ≃
        {β : {β : (ZMod N)ˣ →* ℂˣ // H ≤ β.ker} // D c ≤ β.val.ker} :=
      { toFun := fun β ↦ ⟨⟨β.val, le_sup_right.trans β.property⟩, le_sup_left.trans β.property⟩
        invFun := fun β ↦ ⟨β.val.val, sup_le β.property β.val.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← card_chars_trivialOn, Fintype.card_congr e, Fintype.card_subtype]
    simp
  have h := card_cycles_intermediate (Gamma0Map N).toHomUnits H Gamma0Map_toHomUnits_surjective u
  change Nat.card (cycles (gammaH H) u) = ∑ c : C, (D c ⊔ H).index at h
  rw [h]
  simp_rw [hcount]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  simp [singularCycleCount, D, C, Nat.card_eq_fintype_card, Fintype.card_subtype]

omit [NeZero N] in
theorem index_gammaH (H : Subgroup (ZMod N)ˣ) :
    (gammaH H).index = H.index * (Gamma0 N).index := by
  rw [gammaH, Subgroup.index_map_subtype, H.index_comap_of_surjective
    (Gamma0Map_toHomUnits_surjective (N := N))]

end WeightTwoCusps.CharacterDimension
