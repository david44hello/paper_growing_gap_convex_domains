-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Gap.Analysis

/-!
# Real and complex positive index

For the plane-wave comparison in §2, the energy of a complex wave splits into
the energies of its real and imaginary parts. The argument below uses only
positivity of that sum on nonzero vectors. Neither ambient space is assumed
finite-dimensional, and the real form may be degenerate.
-/

@[expose] public section

namespace Gap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A positive vector orthogonal to a positive subspace gives a positive extension. -/
private theorem positive_sup_span_of_orthogonal
    {b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hsymm : ∀ x y, b x y = b y x)
    {Y : Submodule ℝ V} (hY : ∀ y ∈ Y, y ≠ 0 → 0 < b y y)
    {v : V} (hv : 0 < b v v) (horth : ∀ y ∈ Y, b v y = 0) :
    ∀ z ∈ Y ⊔ Submodule.span ℝ {v}, z ≠ 0 → 0 < b z z := by
  intro z hz hne
  obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  by_cases ha : a = 0
  · subst a
    simp only [zero_smul, add_zero] at hne ⊢
    exact hY y hy hne
  have hyy : 0 ≤ b y y := by
    by_cases hy0 : y = 0
    · simp [hy0]
    exact (hY y hy hy0).le
  have hvy := horth y hy
  have hyv := (hsymm y v).trans hvy
  calc
    b (y + a • v) (y + a • v) = b y y + a ^ 2 * b v v := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hvy, hyv, mul_zero, add_zero, zero_add, sq, mul_assoc]
    _ > 0 := add_pos_of_nonneg_of_pos hyy (mul_pos (sq_pos_of_ne_zero ha) hv)

/-- A bound on the dimensions of finite positive subspaces gives a positive
subspace `Y` of dimension at most `n` whose orthogonal space is nonpositive.
The map `v ↦ Y.dualRestrict (b v)` records all pairings with vectors of `Y`. -/
theorem exists_positive_submodule_nonpos_orthogonal
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ x y, b x y = b y x) (n : ℕ)
    (hbound : ∀ Y : Submodule ℝ V, FiniteDimensional ℝ Y →
      (∀ y ∈ Y, y ≠ 0 → 0 < b y y) → Module.finrank ℝ Y ≤ n) :
    ∃ Y : Submodule ℝ V, FiniteDimensional ℝ Y ∧
      (∀ y ∈ Y, y ≠ 0 → 0 < b y y) ∧ Module.finrank ℝ Y ≤ n ∧
      ∀ v, Y.dualRestrict (b v) = 0 → b v v ≤ 0 := by
  classical
  -- Maximize the attained dimensions, starting with the zero subspace.
  let P : ℕ → Prop := fun k => ∃ Y : Submodule ℝ V, FiniteDimensional ℝ Y ∧
    (∀ y ∈ Y, y ≠ 0 → 0 < b y y) ∧ Module.finrank ℝ Y = k
  have hzero : P 0 := by
    refine ⟨⊥, inferInstance, ?_, by simp⟩
    intro y hy hne
    exact (hne (by simpa using hy)).elim
  obtain ⟨Y, hfin, hY, hmax⟩ := Nat.findGreatest_spec (Nat.zero_le n) hzero
  refine ⟨Y, hfin, hY, hbound Y hfin hY, ?_⟩
  intro v hvanish
  have horth : ∀ y ∈ Y, b v y = 0 := fun y hy =>
    LinearMap.congr_fun hvanish (⟨y, hy⟩ : Y)
  by_contra! hv
  -- A positive vector in the kernel would increase the attained dimension.
  have hout : v ∉ Y := fun hmem => hv.ne' (horth v hmem)
  let Z := Y ⊔ Submodule.span ℝ {v}
  have hlt : Y < Z := Submodule.lt_sup_iff_notMem.mpr hout
  have hZ := positive_sup_span_of_orthogonal hsymm hY hv horth
  have hle : Module.finrank ℝ Z ≤ Nat.findGreatest P n :=
    Nat.le_findGreatest (hbound Z inferInstance hZ) ⟨Z, inferInstance, hZ, rfl⟩
  exact (Submodule.finrank_lt_finrank_of_lt hlt).not_ge (hle.trans_eq hmax.symm)

/-- Transfer a real positive-index bound to a complex space. The scalar tower
identifies the real action on `E` with restriction of its complex action.
`hbound` concerns only finite-dimensional real subspaces of `V`. The maps
`r` and `i` are real-linear, and `hpos` is the sole condition on their pair. -/
theorem complex_finrank_le_of_real_positive_index
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ x y, b x y = b y x) (n : ℕ)
    (hbound : ∀ Y : Submodule ℝ V, FiniteDimensional ℝ Y →
      (∀ y ∈ Y, y ≠ 0 → 0 < b y y) → Module.finrank ℝ Y ≤ n)
    {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    (r i : E →ₗ[ℝ] V)
    (hpos : ∀ x ≠ 0, 0 < b (r x) (r x) + b (i x) (i x)) :
    FiniteDimensional ℂ E ∧ Module.finrank ℂ E ≤ n := by
  obtain ⟨Y, hfin, _, hdim, hnonpos⟩ :=
    exists_positive_submodule_nonpos_orthogonal b hsymm n hbound
  let p : V →ₗ[ℝ] Module.Dual ℝ Y := Y.dualRestrict.comp b
  let F := (p.comp r).prod (p.comp i)
  -- On the kernel of F both real energies are nonpositive.
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    exact (hpos x hne).not_ge (add_nonpos
      (hnonpos (r x) (congrArg Prod.fst hx)) (hnonpos (i x) (congrArg Prod.snd hx)))
  -- Establish finiteness before using natural-valued dimensions.
  have : FiniteDimensional ℝ E := FiniteDimensional.of_injective F hinj
  refine ⟨Module.Finite.of_restrictScalars_finite ℝ ℂ E, ?_⟩
  -- The two dual factors balance the two real dimensions of ℂ.
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex,
    Module.finrank_prod, Subspace.dual_finrank_eq, ← two_mul] at hle
  exact (Nat.le_of_mul_le_mul_left hle zero_lt_two).trans hdim

end Gap
