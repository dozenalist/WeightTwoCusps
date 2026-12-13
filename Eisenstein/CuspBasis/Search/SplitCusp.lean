module

public import Eisenstein.CuspBasis.Search.SplitBoundary
import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! The split-prime Eisenstein eigenvalue is absent from the cusp space in weight above two. -/

public noncomputable section
open UpperHalfPlane HeckeRing.GL2 CongruenceSubgroup
namespace WeightTwoCusps.Eisenstein

private theorem im_productArgument (a : ℕ+) (b : ℕ) (d : ℕ+) (z : ℍ) :
    (productArgument a b d z).im = (a : ℕ) * z.im / (d : ℕ) := by
  simp [productArgument, Complex.mul_im]

/-- Use the supremum of the invariant weighted norm. The split Hecke sum has norm at most
`p^(k-1)/p^(k/2) + p^(k/2)`, strictly below its boundary eigenvalue. -/
theorem eq_zero_of_splitHecke_eigenvalue {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) (hk : 3 ≤ k)
    (f : cuspFormCharSpace (k : ℤ) χ.toUnitHom)
    (eigen : splitHeckeColumn hp (cuspToModFormCharSpace _ _ f) =
      (1 + ((p : ℕ) : ℂ) ^ (k - 1)) • cuspToModFormCharSpace _ _ f) : f = 0 := by
  let g : ℍ → ℂ := f.val
  let t : ℝ := k / 2
  let q : ℝ := (p : ℕ)
  let A := q ^ (k - 1)
  let Y := q ^ t
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast hp.one_lt
  have pq : 0 < q := zero_lt_one.trans hq
  have ht : 0 < t := by dsimp [t]; positivity
  have hY : 1 < Y := Real.one_lt_rpow hq ht
  have pY := zero_lt_one.trans hY
  have hAY : Y < A := by
    dsimp [Y, A]
    rw [← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt hq
    dsimp [t]
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have smaller : A / Y + Y < 1 + A := by
    rw [div_add', div_lt_iff₀ pY] <;>
      first | positivity | nlinarith [mul_pos (sub_pos.mpr hY) (sub_pos.mpr hAY)]
  let W (z : ℍ) := ‖g z‖ * z.im ^ t
  let B := ⨆ z, W z
  obtain ⟨C, hc⟩ := CuspFormClass.exists_bound f.val
  have bounded : BddAbove (Set.range W) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (le_div_iff₀ (Real.rpow_pos_of_pos z.im_pos t)).mp (by simpa [t, g] using hc z)
  have point (z : ℍ) : ‖g z‖ ≤ B / z.im ^ t :=
    (le_div_iff₀ (Real.rpow_pos_of_pos z.im_pos t)).mpr (le_ciSup bounded z)
  have hf : ((cuspToModFormCharSpace (k : ℤ) χ.toUnitHom f).val : ℍ → ℂ) = g * 1 := by
    rw [mul_one, coe_cuspToModFormCharSpace]
    rfl
  have hcol := productColumn_eq_heckeTNat (by omega : 0 < k) hp hs _ hf
  have feq (z : ℍ) :
      (1 + ((p : ℕ) : ℂ) ^ (k-1)) * g z =
      ((p : ℕ) : ℂ) ^ (k-1) * g (productArgument p 0 1 z) +
        (∑ b ∈ Finset.range (p : ℕ), g (productArgument 1 b p z)) / (p : ℕ) := by
    have he := congrArg (fun F : modFormCharSpace (k : ℤ) χ.toUnitHom => F.val z) eigen
    change _ = (1 + ((p : ℕ) : ℂ) ^ (k-1)) *
      (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom f).val z at he
    rw [congrFun (hf.trans (mul_one g)) z] at he
    have hc' := congrFun hcol z
    change _ = (splitHeckeColumn hp (cuspToModFormCharSpace _ _ f)).val z at hc'
    have h1 : p ≠ 1 := fun h => hp.ne_one (congrArg PNat.val h)
    simpa only [productColumn, ite_eq_right h1, mul_one] using he.symm.trans hc'.symm
  have step (z : ℍ) : (1 + A) * W z ≤ (A / Y + Y) * B := by
    let D := z.im ^ t
    have pd : 0 < D := Real.rpow_pos_of_pos z.im_pos _
    have down (b : ℕ) : ‖g (productArgument 1 b p z)‖ ≤ B / (D / Y) := by
      simpa [im_productArgument, Real.div_rpow z.im_pos.le pq.le, D, Y, q] using
        point (productArgument 1 b p z)
    have up : ‖g (productArgument p 0 1 z)‖ ≤ B / (Y * D) := by
      simpa [im_productArgument, Real.mul_rpow pq.le z.im_pos.le, D, Y, q] using
        point (productArgument p 0 1 z)
    have sum := (norm_sum_le (Finset.range (p : ℕ)) (fun b => g (productArgument 1 b p z))).trans
      (Finset.sum_le_sum (fun b _ => down b))
    have bound : ‖(1 + ((p : ℕ) : ℂ) ^ (k-1)) * g z‖ ≤
        A * (B / (Y * D)) + q * (B / (D / Y)) / q := by
      rw [feq]
      apply (norm_add_le ..).trans
      apply add_le_add
      · rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left up (pow_nonneg pq.le _)
      · rw [norm_div, Complex.norm_natCast]
        apply div_le_div_of_nonneg_right _ pq.le
        simpa [q] using sum
    have hnorm : ‖1 + ((p : ℕ) : ℂ) ^ (k-1)‖ = 1 + A := by
      have eq : (1 : ℂ) + ((p : ℕ) : ℂ) ^ (k-1) = ((1 + A : ℝ) : ℂ) := by
        simp [A, q]
      rw [eq, Complex.norm_of_nonneg (by dsimp [A]; positivity)]
    rw [norm_mul, hnorm] at bound
    change (1 + A) * (‖g z‖ * D) ≤ _
    have bm := mul_le_mul_of_nonneg_right bound pd.le
    convert bm using 1 <;> field_simp
  have pos : 0 < 1 + A := by dsimp [A]; positivity
  have top : B ≤ (A / Y + Y) * B / (1 + A) := ciSup_le fun z =>
    (le_div_iff₀ pos).mpr (by simpa only [mul_comm (W z)] using step z)
  have nonpos : B ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge ((le_div_iff₀ pos).mp top)) (by
      simpa only [mul_comm B] using mul_lt_mul_of_pos_right smaller h)
  apply Subtype.ext
  ext z
  apply norm_eq_zero.mp
  exact le_antisymm ((point z).trans (div_nonpos_of_nonpos_of_nonneg nonpos
    (Real.rpow_nonneg z.im_pos.le _))) (norm_nonneg _)

/-- The linear operator giving the translated product columns. -/
def splitHeckeOperator {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) :
    Module.End ℂ (modFormCharSpace (k : ℤ) χ.toUnitHom) :=
  (heckeTNat (N := N) (k : ℤ) p).restrict (fun _ h => heckeTNat_mem_modFormCharSpace _ _ hp h)

/-- The operator whose Fourier columns supply the targets in `Search.cuspTargets`. -/
def splitHeckeDifference {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) :
    Module.End ℂ (modFormCharSpace (k : ℤ) χ.toUnitHom) :=
  splitHeckeOperator hp -
    (1 + ((p : ℕ) : ℂ) ^ (k - 1)) • LinearMap.id

/-- The restriction of the split difference to the cuspidal subspace is surjective. -/
theorem map_cusps_splitHeckeDifference {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) (hk : 3 ≤ k) :
    (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom)).map (splitHeckeDifference hp) =
      LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom) := by
  let C := cuspToModFormCharSpace (k : ℤ) χ.toUnitHom
  let D := splitHeckeDifference (k := k) (χ := χ) hp
  have mem (x) : D x ∈ LinearMap.range C := splitHeckeDifference_mem_range hp hs (by omega) x
  let R := D.restrict (p := LinearMap.range C) (fun x _ => mem x)
  have inj : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨f, hf⟩ := x.property
    have h : D (C f) = 0 := by rw [hf]; exact congrArg Subtype.val hx
    have e := eq_zero_of_splitHecke_eigenvalue hp hs hk f (sub_eq_zero.mp h)
    apply Subtype.ext
    rw [← hf, e, map_zero]
    rfl
  apply le_antisymm
  · rintro _ ⟨x, _, rfl⟩
    exact mem x
  · intro x hx
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective inj ⟨x, hx⟩
    exact ⟨v.val, v.property, congrArg Subtype.val hv⟩

/-- If the ordinary products already contain the cusp space, their split differences
supply all its target directions. This includes the entire modular-form space as a special case. -/
theorem map_products_of_cusp_le {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) (hk : 3 ≤ k)
    (P : Submodule ℂ (modFormCharSpace (k : ℤ) χ.toUnitHom))
    (cover : LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom) ≤ P) :
    P.map (splitHeckeDifference hp) =
      LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom) := by
  apply le_antisymm
  · rintro _ ⟨x, _, rfl⟩
    exact splitHeckeDifference_mem_range hp hs (by omega) x
  · conv_lhs => rw [← map_cusps_splitHeckeDifference hp hs hk]
    exact Submodule.map_mono cover

/-- Every cusp form is a split difference at the very prime used by the selector. -/
theorem range_splitHeckeDifference {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) (hk : 3 ≤ k) :
    LinearMap.range (splitHeckeDifference (k := k) (χ := χ) hp) =
      LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom) := by
  rw [← Submodule.map_top]
  exact map_products_of_cusp_le hp hs hk ⊤ le_top

/-- If the products span modulo the kernel of the split difference, their differences span
the cusp space. The coordinate solver in ordinary mode must still express these in `P`. -/
theorem map_products_splitHeckeDifference {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) (hk : 3 ≤ k)
    (P : Submodule ℂ (modFormCharSpace (k : ℤ) χ.toUnitHom))
    (spans : P ⊔ LinearMap.ker (splitHeckeDifference hp) = ⊤) :
    P.map (splitHeckeDifference hp) =
      LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom) := by
  rw [← range_splitHeckeDifference hp hs hk, ← Submodule.map_top, ← spans, Submodule.map_sup]
  apply le_antisymm le_sup_left
  apply sup_le le_rfl
  rintro _ ⟨x, hx, rfl⟩
  rw [LinearMap.mem_ker.mp hx]
  exact Submodule.zero_mem _

/-- Spanning modulo the kernel suffices once the translated columns are admitted:
each target is a translated product combination minus a multiple of an ordinary one. -/
theorem cusp_le_products_sup_hecke {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1) (hk : 3 ≤ k)
    (P : Submodule ℂ (modFormCharSpace (k : ℤ) χ.toUnitHom))
    (spans : P ⊔ LinearMap.ker (splitHeckeDifference hp) = ⊤) :
    LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom) ≤
      P ⊔ P.map (splitHeckeOperator hp) := by
  rw [← map_products_splitHeckeDifference hp hs hk P spans]
  rintro _ ⟨x, hx, rfl⟩
  apply Submodule.sub_mem
  · exact (show P.map (splitHeckeOperator hp) ≤ P ⊔ P.map (splitHeckeOperator hp) from le_sup_right)
      ⟨x, hx, rfl⟩
  · exact (show P ≤ P ⊔ P.map (splitHeckeOperator hp) from le_sup_left) (P.smul_mem _ hx)

end WeightTwoCusps.Eisenstein
