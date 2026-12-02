module

public import Dimension.Character.Genus
public import Dimension.Character.Intermediate

/-! # Executable intermediate congruence subgroups -/

@[expose] public section
open CongruenceSubgroup
open scoped MatrixGroups

namespace WeightTwoCusps.CharacterDimension

section Generated

variable {G : Type*} [Group G] [DecidableEq G]

def closeStep (s : Finset G) : Finset G :=
  insert 1 ((s ∪ s.image Inv.inv) ∪ Finset.image₂ (· * ·) s s)

theorem subset_closeStep (s : Finset G) : s ⊆ closeStep s := by
  intro x hx
  simp [closeStep, hx]

theorem closure_closeStep (s : Finset G) :
    Subgroup.closure (closeStep s : Set G) = Subgroup.closure (s : Set G) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono (subset_closeStep s))
  intro x hx
  change x ∈ closeStep s at hx
  simp only [closeStep, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_image₂] at hx
  rcases hx with rfl | ((hx | ⟨y, hy, rfl⟩) | ⟨y, hy, z, hz, rfl⟩)
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure hx
  · exact Subgroup.inv_mem _ (Subgroup.subset_closure hy)
  · exact Subgroup.mul_mem _ (Subgroup.subset_closure hy) (Subgroup.subset_closure hz)

/-- Compute the generated subgroup by adjoining inverses and products until the
table stabilizes. Each proper expansion strictly increases its cardinality. -/
def generatedElements [Fintype G] (s : Finset G) : {t : Finset G // (t : Set G) = Subgroup.closure (s : Set G)} :=
  if hs : closeStep s = s then by
    have hin {x : G} (hx : x ∈ closeStep s) : x ∈ s := hs ▸ hx
    let H : Subgroup G := {
      carrier := s
      one_mem' := hin (Finset.mem_insert_self ..)
      inv_mem' := fun hx ↦ hin (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
      mul_mem' := fun hx hy ↦ hin (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, hx, _, hy, rfl⟩))) }
    exact ⟨s, congrArg (fun J : Subgroup G ↦ (J : Set G)) (Subgroup.closure_eq H).symm⟩
  else
    let t := generatedElements (closeStep s)
    ⟨t.val, t.property.trans (congrArg (fun J : Subgroup G ↦ (J : Set G)) (closure_closeStep s))⟩
termination_by Fintype.card G - s.card
decreasing_by
  have hlt := Finset.card_lt_card (lt_of_le_of_ne (subset_closeStep s) (Ne.symm hs))
  have hu := Finset.card_le_univ (closeStep s)
  omega

instance generatedMembership [Fintype G] (s : Finset G) : DecidablePred (· ∈ Subgroup.closure (s : Set G)) :=
  let t := generatedElements s
  fun u ↦ decidable_of_iff (u ∈ t.val) (Set.ext_iff.mp t.property u)

end Generated

variable {N : ℕ} [NeZero N]

/-- Test membership of a residue in a subgroup of the units, returning false on nonunits. -/
def unitMember (H : Subgroup (ZMod N)ˣ) [DecidablePred (· ∈ H)] (a : ZMod N) : Bool :=
  if h : a.val.Coprime N then decide (ZMod.unitOfCoprime a.val h ∈ H) else false

theorem unitMember_iff (H : Subgroup (ZMod N)ˣ) [DecidablePred (· ∈ H)] (u : (ZMod N)ˣ) :
    unitMember H u = true ↔ u ∈ H := by
  have hc := ZMod.val_coe_unit_coprime u
  have hu : ZMod.unitOfCoprime (u : ZMod N).val hc = u := Units.ext (by simp)
  simp only [unitMember, dite_eq_left hc, hu, decide_eq_true_eq]

theorem reducedIntermediate_iff (H : Subgroup (ZMod N)ˣ) [DecidablePred (· ∈ H)]
    (A : SL(2, ZMod N)) : A ∈ (gammaH H).map (reduction N) ↔
      A 1 0 = 0 ∧ unitMember H (A 1 1) = true := by
  obtain ⟨g, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective A
  change g ∈ ((gammaH H).map (reduction N)).comap (reduction N) ↔ _
  rw [Subgroup.comap_map_eq_self ((CongruenceSubgroup.Gamma_le_Gamma1 N).trans (gamma1_le_gammaH H))]
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨Gamma0_mem.mp δ.property, (unitMember_iff H ((Gamma0Map N).toHomUnits δ)).mpr hδ⟩
  · rintro ⟨hg, hd⟩
    let δ : Gamma0 N := ⟨g, Gamma0_mem.mpr hg⟩
    exact ⟨δ, (unitMember_iff H ((Gamma0Map N).toHomUnits δ)).mp hd, rfl⟩

/-- Reduction of the intermediate group, with an executable bottom-row membership test. -/
def intermediateSubgroup (H : Subgroup (ZMod N)ˣ) [DecidablePred (· ∈ H)] :
    Subgroup SL(2, ZMod N) where
  carrier := {A | A 1 0 = 0 ∧ unitMember H (A 1 1) = true}
  one_mem' := (reducedIntermediate_iff H 1).mp (Subgroup.one_mem _)
  mul_mem' {A B} ha hb := (reducedIntermediate_iff H _).mp
    (Subgroup.mul_mem _ ((reducedIntermediate_iff H A).mpr ha) ((reducedIntermediate_iff H B).mpr hb))
  inv_mem' {A} ha := (reducedIntermediate_iff H _).mp (Subgroup.inv_mem _ ((reducedIntermediate_iff H A).mpr ha))

instance (H : Subgroup (ZMod N)ˣ) [DecidablePred (· ∈ H)] : DecidablePred (· ∈ intermediateSubgroup H) :=
  fun A ↦ inferInstanceAs (Decidable (A 1 0 = 0 ∧ unitMember H (A 1 1) = true))

theorem intermediateSubgroup_comap (H : Subgroup (ZMod N)ˣ) [DecidablePred (· ∈ H)] :
    (intermediateSubgroup H).comap (reduction N) = gammaH H := by
  rw [show intermediateSubgroup H = (gammaH H).map (reduction N) from
    Subgroup.ext fun A ↦ (reducedIntermediate_iff H A).symm]
  exact Subgroup.comap_map_eq_self ((CongruenceSubgroup.Gamma_le_Gamma1 N).trans (gamma1_le_gammaH H))

theorem finrank_intermediate_genus (H : Subgroup (ZMod N)ˣ) [DecidablePred (· ∈ H)] (h : -1 ∈ H) :
    Module.finrank ℂ (CuspForm (gammaH H) 2) = genus (intermediateSubgroup H) := by
  rw [← intermediateSubgroup_comap H]
  apply finrank_weightTwo_comap
  change (reduction N (-1)) 1 0 = 0 ∧ unitMember H ((reduction N (-1)) 1 1) = true
  simpa [reduction, Matrix.one_apply] using (unitMember_iff H (-1)).mpr h

end WeightTwoCusps.CharacterDimension
