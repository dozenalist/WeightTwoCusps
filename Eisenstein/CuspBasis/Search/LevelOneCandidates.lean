module

public import Eisenstein.CuspBasis.Search.LevelOne

/-! Exact membership in the full-level ordinary candidate arrays. -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The actual product array includes every split into two even weights of at
least four, once the smaller factor is placed first. Both factors have trivial
primitive characters and dilation one. -/
theorem mem_levelOneCandidates_iff (k : ℕ) (c : ProductColumn) :
    c ∈ (levelOneCandidates k).map Subtype.val ↔
      ∃ w v : ℕ, 4 ≤ w ∧ w ≤ v ∧ Even w ∧ Even v ∧ w + v = k ∧
        c = ⟨1, principalFactor w, principalFactor v⟩ := by
  rw [levelOneCandidates, Array.map_filterMap, Array.mem_filterMap]
  constructor
  · rintro ⟨w, _, h⟩
    split at h
    · rename_i conditions
      obtain ⟨hw, _, he, he'⟩ := conditions
      cases h
      exact ⟨w, k - w, hw, by omega, Nat.even_iff.mpr he, Nat.even_iff.mpr he', by omega, rfl⟩
    · cases h
  · rintro ⟨w, v, hw, hv, he, he', rfl, rfl⟩
    have sub : w + v - w = v := by omega
    have conditions : 4 ≤ w ∧ w ≤ (w + v) / 2 ∧ w % 2 = 0 ∧ (w + v - w) % 2 = 0 :=
      ⟨hw, by omega, Nat.even_iff.mp he, by simpa only [sub] using Nat.even_iff.mp he'⟩
    refine ⟨w, by simp only [columnIndices_eq_range, Array.mem_range]; omega, ?_⟩
    rw [dite_eq_left conditions]
    simp [sub]

/-- The individual-series array consists exactly of the normalized principal
Eisenstein series in even weights at least four. -/
theorem mem_levelOneSingles_iff (k : ℕ) (c : ProductColumn) :
    c ∈ (levelOneSingles k).map Subtype.val ↔
      4 ≤ k ∧ Even k ∧ c = ⟨1, principalFactor k, Factor.unit⟩ := by
  unfold levelOneSingles
  split
  · rename_i h
    have hk : 4 ≤ k := by omega
    simp [hk, Nat.even_iff.mpr h.2]
  · rename_i h
    have no : ¬ (4 ≤ k ∧ Even k) := by
      rintro ⟨hk, even⟩
      exact h ⟨by omega, Nat.even_iff.mp even⟩
    simp [← and_assoc, no]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
