module

public import Eisenstein.CuspBasis.Certificate

/-! # Checking all-degree denominator witnesses for rational Eisenstein products -/

@[expose] public noncomputable section
open UpperHalfPlane DirichletCharacter
namespace WeightTwoCusps.Eisenstein

abbrev integerCoefficients := (Int.castRingHom ℂ).range

/-- An integer multiple clears the constant denominator. At positive degrees
the ordinary Eisenstein formula is an integer divisor sum. -/
theorem clearsFactor {u v : ℕ} [NeZero u] [NeZero v] (k t : ℕ+)
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u) (D : ℕ)
    (ha : ∀ n : ℕ, α n ∈ integerCoefficients)
    (hb : ∀ n : ℕ, β n ∈ integerCoefficients)
    (h0 : (D : ℂ) * (qExpansion 1 (productFactor k α β t)).coeff 0 ∈ integerCoefficients)
    (nc : ¬ ((k : ℕ) = 2 ∧ v = 1 ∧ u = 1))
    (hp : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ)) (n : ℕ) :
    (D : ℂ) * (qExpansion 1 (productFactor k α β t)).coeff n ∈ integerCoefficients := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact h0
  rw [qExpansion_productFactor_coeff _ _ _ _ nc hp, fourierCoeff, ite_eq_right h.ne']
  apply Subring.mul_mem _ (natCast_mem _ _)
  split
  · rw [twistedDivisorSum_apply]
    exact Subring.sum_mem _ fun d _ ↦ Subring.mul_mem _
      (Subring.mul_mem _ (hb _) (ha _)) (Subring.pow_mem _ (natCast_mem _ _) _)
  · exact Subring.zero_mem _

theorem principalIntegral {N : ℕ} (n : ℕ) :
    (1 : DirichletCharacter ℂ N) n ∈ integerCoefficients := by
  rw [Tactic.principal_apply_nat]
  split <;> simp

theorem clearsCorrected (α β : DirichletCharacter ℂ 1) (t : ℕ+) (D : ℕ)
    (h0 : (D : ℂ) * (qExpansion 1 (productFactor 2 α β t)).coeff 0 ∈ integerCoefficients)
    (n : ℕ) :
    (D : ℂ) * (qExpansion 1 (productFactor 2 α β t)).coeff n ∈ integerCoefficients := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact h0
  rw [coeff_corrected_factor, ite_eq_right h.ne']
  ring_nf
  split <;> repeat first
    | apply Subring.sub_mem
    | apply Subring.mul_mem
    | exact natCast_mem _ _
    | exact Subring.zero_mem _

theorem quadraticIntegral {N : ℕ} [NeZero N] (xs : List ℕ) (h₁ h₂) (n : ℕ) :
    CharacterKernel.characterOfExponents (exponentTableHom N 2 xs h₁ h₂) (n : ZMod N)
      ∈ integerCoefficients := by
  rw [characterOfExponents_apply_table, stdAddChar_two]
  split
  · exact Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _
  · exact Subring.zero_mem _

/-- Apply the integral scaling certificate to an unshifted single series. -/
theorem clearsSingle (D : ℕ) (m : ℤ) (c : ℂ) (f : ℍ → ℂ)
    (hf : ∀ n, (D : ℂ) * (qExpansion 1 f).coeff n ∈ integerCoefficients)
    (hc : c = (m : ℂ) * D) (n : ℕ) :
    c * (qExpansion 1 f).coeff n ∈ integerCoefficients := by
  rw [hc, mul_assoc]
  exact Subring.mul_mem _ (intCast_mem _ _) (hf n)

theorem clearsProduct (w D E : ℕ) (m : ℤ) (c : ℂ) (f g : ℍ → ℂ)
    (ha : AnalyticAt ℂ (cuspFunction 1 f) 0) (hb : AnalyticAt ℂ (cuspFunction 1 g) 0)
    (hf : ∀ n, (D : ℂ) * (qExpansion 1 f).coeff n ∈ integerCoefficients)
    (hg : ∀ n, (E : ℂ) * (qExpansion 1 g).coeff n ∈ integerCoefficients)
    (hc : c = (m : ℂ) * D * E) (n : ℕ) :
    c * (qExpansion 1 (productColumn w 1 f g)).coeff n ∈ integerCoefficients := by
  rw [qExpansion_productColumn_one_coeff w n ha hb, Finset.mul_sum]
  apply Subring.sum_mem
  intro i _
  rw [hc, show (m : ℂ) * D * E * ((qExpansion 1 f).coeff i * (qExpansion 1 g).coeff (n-i)) =
    m * ((D : ℂ) * (qExpansion 1 f).coeff i) * ((E : ℂ) * (qExpansion 1 g).coeff (n-i)) by ring]
  exact Subring.mul_mem _ (Subring.mul_mem _ (intCast_mem _ _) (hf i)) (hg _)

theorem integralCombination (ts : List (ℂ × (ℍ → ℂ)))
    (ha : ∀ t ∈ ts, AnalyticAt ℂ (cuspFunction 1 t.2) 0)
    (hc : ∀ t ∈ ts, ∀ n, t.1 * (qExpansion 1 t.2).coeff n ∈ integerCoefficients) :
    HasIntegralExpansion (productCombination ts) := by
  intro n
  rw [qExpansion_productCombination ts ha]
  clear ha
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, map_add, PowerSeries.coeff_smul, smul_eq_mul]
    exact Subring.add_mem _ (hc _ List.mem_cons_self n)
      (ih (fun u hu ↦ hc u (List.mem_cons_of_mem _ hu)))

end WeightTwoCusps.Eisenstein
