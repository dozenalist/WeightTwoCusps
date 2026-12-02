module

public import Dimension.Character.Space
public import WeightTwoCusps.EtaQuotient.QExpansion.ModularForm
import Mathlib.Tactic

/-! # Lower bounds from leading orders of modular forms

Products add Fourier orders. Consequently a full interval of orders in one
weight supplies a full interval in every multiple of that weight. At genus-zero
levels the eta quotients realizing the initial interval can be found by
prescribing their cuspidal divisors as in Rouse and Webb, Theorem 11.
-/

@[expose] public noncomputable section

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

/-- Every order from zero through `m` occurs at infinity at the given weight. -/
def HasFourierOrders (N : ℕ) (k : ℤ) (m : ℕ) : Prop :=
  ∀ j ≤ m, ∃ f : ModularForm (Gamma0 N) k, (qExpansion 1 f).order = (j : ℕ∞)

theorem HasFourierOrders.add {k l : ℤ} {a b : ℕ}
    (ha : HasFourierOrders N k a) (hb : HasFourierOrders N l b) :
    HasFourierOrders N (k + l) (a + b) := by
  intro j hj
  obtain ⟨f, hf⟩ := ha (min j a) (min_le_right ..)
  obtain ⟨g, hg⟩ := hb (j - min j a) (by omega)
  refine ⟨f.mul g, ?_⟩
  rw [ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N),
    PowerSeries.order_mul, hf, hg, ← Nat.cast_add]
  congr 1
  omega

theorem HasFourierOrders.mul {k : ℤ} {m : ℕ} (h : HasFourierOrders N k m) (l : ℕ) :
    HasFourierOrders N (l * k) (l * m) := by
  induction l with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    rintro j hj
    obtain rfl : j = 0 := by omega
    exact ⟨1, by change (qExpansion 1 (1 : ℍ → ℂ)).order = _; simp [qExpansion_one]⟩
  | succ l ih => simpa only [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul] using ih.add h

theorem HasFourierOrders.le_finrank {k : ℤ} {m : ℕ} (h : HasFourierOrders N k m) :
    m + 1 ≤ Module.finrank ℂ (ModularForm (Gamma0 N) k) := by
  classical
  choose f hf using fun i : Fin (m + 1) ↦ h i (by omega)
  have hind : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let Q := TauCeti.ModularForm.qExpansionLinearMap one_pos
        (TauCeti.one_mem_strictPeriods_Gamma0_map N) k
      have hz := congrArg (fun v ↦ (Q v).coeff i.val) ha
      simp only [map_sum, map_smul, map_zero, smul_eq_mul, Q,
        TauCeti.ModularForm.qExpansionLinearMap_apply] at hz
      rw [Finset.sum_eq_single i] at hz
      · have hn : qExpansion 1 (f i) ≠ 0 := by
          intro he
          simpa [he] using hf i
        have hc := PowerSeries.coeff_order hn
        rw [hf i, ENat.toNat_natCast] at hc
        exact (mul_eq_zero.mp hz).resolve_right hc
      · intro t _ hne
        rcases lt_or_gt_of_ne hne with ht | ht
        · simp [ih t ht]
        · rw [PowerSeries.coeff_of_lt_order _ (by rw [hf t]; exact_mod_cast ht), mul_zero]
      · simp
  simpa using hind.fintype_card_le_finrank

omit [NeZero N] in
/-- A finite collection of Newman–Ligozat certificates establishes the initial interval. -/
theorem hasFourierOrders_of_eta {k : ℤ} {m : ℕ} (r : Fin (m + 1) → Fin N → ℤ)
    (hr : ∀ i, EtaQuotient.NewmanLigozatConditions N (r i) k ∧
      EtaQuotient.infinityOrder N (r i) = i.val) : HasFourierOrders N k m := by
  intro j hj
  let i : Fin (m + 1) := ⟨j, by omega⟩
  exact ⟨etaQuotientMF N (r i) (hr i).1, (etaQuotientMF_qExpansion_order ..).trans
    (congrArg (Nat.cast : ℕ → ℕ∞) (hr i).2)⟩

end WeightTwoCusps.CharacterDimension
