module

public import Dimension.Character.EllipticCycles

/-! # Moving the fixed elliptic cycles to the affine root chart -/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

/-- A sum over elliptic cycles supported on singleton cycles can be evaluated
on the affine roots parametrizing the fixed cosets. -/
theorem finsum_elliptic_cycles_eq_affine_sum (N : ℕ) [NeZero N] (d : SL(2,ℤ))
    (P : ZMod N → Prop) [DecidablePred P] {M : Type*} [AddCommMonoid M]
    (w : cycles (Gamma0 N) d → M)
    (hfixed : ∀ g : SL(2,ℤ), d • (g : SL(2,ℤ) ⧸ Gamma0 N) = g ↔
      ∃ x, P x ∧ (g : SL(2,ℤ) ⧸ Gamma0 N) = gamma0AffineRep N x)
    (hzero : ∀ g : SL(2,ℤ), d • (g : SL(2,ℤ) ⧸ Gamma0 N) ≠ g →
      w (cycleClass (Gamma0 N) d g) = 0) :
    ∑ᶠ q, w q = ∑ x ∈ Finset.univ.filter P, w (cycleClass (Gamma0 N) d (gamma0AffineRep N x)) := by
  classical
  let O := cycles (Gamma0 N) d
  let : Fintype O := Fintype.ofFinite _
  let e (x : ZMod N) : O := cycleClass (Gamma0 N) d (gamma0AffineRep N x)
  rw [finsum_eq_sum_of_fintype]
  symm
  apply Finset.sum_of_injOn e _ (fun _ _ ↦ Finset.mem_univ _) _ (fun _ _ ↦ rfl)
  · intro x hx y _ hxy
    exact affine_injective (coset_eq_of_fixed_cycle
      ((hfixed _).mpr ⟨x,(Finset.mem_filter.mp hx).2,rfl⟩) hxy)
  · intro q _ hq
    rw [← cycleClass_out q]
    apply hzero
    intro hg
    obtain ⟨x,hx,he⟩ := (hfixed _).mp hg
    apply hq
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, ?_⟩
    exact (congrArg (fun z : SL(2,ℤ) ⧸ Gamma0 N ↦ (⟦z⟧ : O)) he.symm).trans (cycleClass_out q)

end WeightTwoCusps.CharacterDimension
