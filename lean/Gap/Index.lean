-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module


public import Gap.Analysis

/-!
# The strict spectral index comparison at unit frequency

`IndexSystem` records the domain-dependent analytic inputs at the level of forms.
`IndexSystem.projected_injective` proves the comparison map is injective, including
at the common spectral endpoint. `IndexSystem.index_bound` takes the supremum over
positive subspaces and allows infinite Neumann rank. For a single finite comparison,
`IndexSystem.indexData` packages the ranks for `IndexData.bound`.
-/

@[expose] public section

noncomputable section

namespace Gap

open MeasureTheory FourierTransform Laplacian
open scoped ContDiff SchwartzMap

section FreeSpace

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- A distributional multiplier identity for an L² function gives an a.e. identity.
Only local integrability of the product is needed, even for an unbounded symbol. -/
theorem ae_mul_eq_zero_of_distribution (f : Lp (α := X) ℂ 2)
    {m : X → ℂ} (hm : m.HasTemperateGrowth)
    (h : TemperedDistribution.smulLeftCLM ℂ m (f : 𝓢'(X, ℂ)) = 0) :
    ∀ᵐ x ∂volume, m x * f x = 0 := by
  have hi : LocallyIntegrable (fun x => m x * f x) volume :=
    LocallyIntegrable.continuous_mul hm.1.continuous ((Lp.memLp f).locallyIntegrable (by norm_num))
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi
  intro g hg hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  calc
    _ = TemperedDistribution.smulLeftCLM ℂ m (f : 𝓢'(X, ℂ)) (hc'.toSchwartzMap hg') := by
      rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards with x
      simp [hm, smul_eq_mul, ← Complex.coe_smul, mul_assoc, mul_left_comm]
    _ = 0 := by simp [h]

open Real in
/-- At energy one, mathlib's Fourier convention puts the characteristic sphere at
radius `1 / (2π)`. Its Lebesgue measure is zero in every finite dimension. -/
theorem helmholtz_symbol_ne_zero_ae :
    ∀ᵐ x : X ∂volume, Complex.ofReal (-(2 * π) ^ 2) * Complex.ofReal (‖x‖ ^ 2) + 1 ≠ 0 := by
  have hs : ∀ᵐ x : X ∂volume, x ∉ Metric.sphere (0 : X) (1 / (2 * π)) := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using
      Measure.addHaar_sphere_of_ne_zero (volume : Measure X) 0
        (show 1 / (2 * π) ≠ (0 : ℝ) by positivity)
  filter_upwards [hs] with x hx
  intro hz
  apply hx
  rw [Metric.mem_sphere, dist_zero_right, eq_div_iff (by positivity)]
  have hr : -(2 * π) ^ 2 * ‖x‖ ^ 2 + 1 = (0 : ℝ) := by exact_mod_cast hz
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow]
  linarith

open Real in
/-- Free-space uniqueness, starting from the weak equation on all Schwartz tests. -/
theorem free_helmholtz_eq_zero (f : Lp (α := X) ℂ 2)
    (h : Δ (f : 𝓢'(X, ℂ)) + (f : 𝓢'(X, ℂ)) = 0) : f = 0 := by
  let q : X → ℂ := fun x => Complex.ofReal (‖x‖ ^ 2)
  let c := Complex.ofReal (-(2 * π) ^ 2)
  have hq : q.HasTemperateGrowth := by unfold q; fun_prop
  have hcq : (c • q).HasTemperateGrowth := by fun_prop
  have ho : (fun _ : X => (1 : ℂ)).HasTemperateGrowth := by fun_prop
  rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_apply, ← Complex.coe_smul (-(2 * π) ^ 2)] at h
  have hF := congrArg (fun u : 𝓢'(X, ℂ) => 𝓕 u) h
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul,
    fourier_fourierInv_eq, Lp.fourier_toTemperedDistribution_eq,
    FourierTransform.fourier_zero] at hF
  have hm : TemperedDistribution.smulLeftCLM ℂ (c • q + fun _ : X => (1 : ℂ))
      ((𝓕 f : Lp ℂ 2 (volume : Measure X)) : 𝓢'(X, ℂ)) = 0 := by
    rw [TemperedDistribution.smulLeftCLM_add hcq ho, TemperedDistribution.smulLeftCLM_smul hq]
    change c • TemperedDistribution.smulLeftCLM ℂ q (Lp.toTemperedDistribution (𝓕 f)) +
      TemperedDistribution.smulLeftCLM ℂ (fun _ : X => 1) (Lp.toTemperedDistribution (𝓕 f)) = 0
    rw [TemperedDistribution.smulLeftCLM_const, one_smul]
    exact hF
  have hz : 𝓕 f = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [ae_mul_eq_zero_of_distribution (𝓕 f) (hcq.add ho) hm,
      helmholtz_symbol_ne_zero_ae (X := X)] with x hx hne
    exact (mul_eq_zero.mp hx).resolve_left hne
  exact norm_eq_zero.mp (by rw [← Lp.norm_fourier_eq f, hz, norm_zero])

end FreeSpace

section Spectral

variable {N E : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup E] [Module ℂ E]

/-- The equality case for a Hermitian form nonpositive on a subspace follows
by applying Cauchy–Schwarz to the negative of the restricted form. -/
theorem energy_zero_on_subspace (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (hs : B.IsSymm)
    (S : Submodule ℂ E) (hn : ∀ x ∈ S, (B x x).re ≤ 0)
    {u : E} (hu : u ∈ S) (heq : (B u u).re = 0) {v : E} (hv : v ∈ S) :
    B v u = 0 := by
  let core : PreInnerProductSpace.Core ℂ S := {
    inner x y := -B x y
    conj_inner_symm x y := by rw [map_neg, hs.eq]
    re_inner_nonneg x := by
      change 0 ≤ (-B x.val x.val).re
      rw [Complex.neg_re]
      exact neg_nonneg.mpr (hn x x.property)
    add_left x y z := by simp [add_comm]
    smul_left x y r := by simp }
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) (⟨u, hu⟩ : S) (⟨v, hv⟩ : S)
  change ‖-B u v‖ * ‖-B v u‖ ≤ (-B u u).re * (-B v v).re at h
  rw [norm_neg, norm_neg, Complex.neg_re, heq, neg_zero, zero_mul, ← hs.eq v u,
    Complex.norm_conj] at h
  exact norm_eq_zero.mp (eq_zero_of_mul_self_eq_zero (le_antisymm h (by positivity)))

/-- The low spectral subspace reduces the form. A zero-energy element in the
projection kernel therefore solves the weak Neumann equation against every test. -/
theorem weak_neumann_of_equality (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (hs : B.IsSymm)
    (P : E →ₗ[ℂ] N) (i : N →ₗ[ℂ] E) (hi : ∀ n, P (i n) = n)
    (hn : ∀ x, P x = 0 → (B x x).re ≤ 0)
    (ho : ∀ x, P x = 0 → ∀ n, B (i n) x = 0)
    {u : E} (hu : P u = 0) (heq : (B u u).re = 0) (v : E) : B v u = 0 := by
  have hv : v - i (P v) ∈ LinearMap.ker P := by rw [LinearMap.mem_ker, map_sub, hi, sub_self]
  have h := energy_zero_on_subspace B hs (LinearMap.ker P) hn (u := u) hu heq hv
  rwa [map_sub, LinearMap.sub_apply, ho u hu, sub_zero] at h

end Spectral

/-- Abstract data for the index argument at energy one. The fields below
encode the form identities for Dirichlet data `D`, wave parameters `F`,
projection coordinates `N` and an ambient space `E`. The geometric
interpretation comes from the application. No dimension bound is assumed. -/
structure IndexSystem (D F N E : Type*) [AddCommGroup D] [Module ℂ D]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup E] [Module ℂ E] where
  /-- Mass minus Dirichlet energy, conjugate linear in the first variable. -/
  B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ
  /-- Hermitian symmetry gives the second mixed term from the first. -/
  hermitian : B.IsSymm
  /-- Realize the Dirichlet modes in the ambient form domain. -/
  dir : D →ₗ[ℂ] E
  /-- The Dirichlet spectral cut includes the endpoint. -/
  dir_nonneg : ∀ d, 0 ≤ (B (dir d) (dir d)).re
  /-- The form of the operator on sphere densities. -/
  K : F →ₗ⋆[ℂ] F →ₗ[ℂ] ℂ
  /-- Plane-wave synthesis on the domain. -/
  wave : F →ₗ[ℂ] E
  /-- The plane-wave volume formula. -/
  wave_energy : ∀ f, B (wave f) (wave f) = K f f
  /-- The interior Helmholtz identity tested on the Dirichlet modes. -/
  wave_orth : ∀ d f, B (dir d) (wave f) = 0
  /-- A linear map onto `N` with right inverse `low` and form-nonpositive kernel. -/
  proj : E →ₗ[ℂ] N
  /-- Inclusion of the low modes into the form domain. -/
  low : N →ₗ[ℂ] E
  /-- Projection fixes the low modes. -/
  proj_low : ∀ n, proj (low n) = n
  /-- The complementary spectral cut starts at one. -/
  ker_nonpos : ∀ u, proj u = 0 → (B u u).re ≤ 0
  /-- The two Neumann spectral sectors are orthogonal for the form. -/
  low_orth : ∀ u, proj u = 0 → ∀ n, B (low n) u = 0
  /-- The dimension of the Euclidean domain in the zero-extension identity. -/
  dim : ℕ
  /-- An injective realization of `D` in Euclidean L² satisfying `extension_identity`. -/
  extend : D →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin dim)))
  extend_injective : Function.Injective extend
  /-- Restrict the conjugate of a Schwartz test to the domain. -/
  test : 𝓢(EuclideanSpace ℝ (Fin dim), ℂ) → E
  /-- Weak integration by parts for zero-trace data. The complex conjugation
  in the first argument of `B` cancels the one in `test`. -/
  extension_identity : ∀ d φ,
    B (test φ) (dir d) = Lp.toTemperedDistribution (extend d) (Δ φ + φ)

namespace IndexSystem

variable {D F N E : Type*} [AddCommGroup D] [Module ℂ D]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup E] [Module ℂ E] (S : IndexSystem D F N E)

/-- A strictly positive subspace of the sphere form, with no maximality condition. -/
def Positive (W : Submodule ℂ F) : Prop :=
  ∀ w : W, w ≠ 0 → 0 < (S.K w w).re

/-- A Dirichlet vector satisfying the full weak Neumann identity extends
to a free-space solution. -/
theorem extension_solves {d : D} (h : ∀ v, S.B v (S.dir d) = 0) :
    Δ (Lp.toTemperedDistribution (S.extend d)) + Lp.toTemperedDistribution (S.extend d) = 0 := by
  ext φ
  have hφ := h (S.test φ)
  rw [S.extension_identity, map_add] at hφ
  change (Δ (Lp.toTemperedDistribution (S.extend d))) φ +
    Lp.toTemperedDistribution (S.extend d) φ = 0
  rw [TemperedDistribution.laplacian_apply_apply]
  exact hφ

/-- The possible endpoint intersection contributes no vector to the kernel.
This argument allows equality in both spectral inequalities. -/
theorem dir_eq_zero_of_projected_zero {d : D} (h : S.proj (S.dir d) = 0) : d = 0 := by
  have heq := le_antisymm (S.ker_nonpos _ h) (S.dir_nonneg d)
  have hw := weak_neumann_of_equality S.B S.hermitian S.proj S.low S.proj_low
    S.ker_nonpos S.low_orth h heq
  apply S.extend_injective
  rw [map_zero]
  exact free_helmholtz_eq_zero _ (S.extension_solves hw)

/-- The two cross terms vanish. This proves the energy splitting without
assuming injectivity of either synthesis map. -/
theorem energy_add (d : D) (f : F) :
    (S.B (S.dir d + S.wave f) (S.dir d + S.wave f)).re =
      (S.B (S.dir d) (S.dir d)).re + (S.K f f).re := by
  have hc : S.B (S.wave f) (S.dir d) = 0 := by
    rw [← S.hermitian.eq, S.wave_orth, map_zero]
  simp only [map_add, LinearMap.add_apply, S.wave_orth, hc,
    S.wave_energy, zero_add, add_zero, Complex.add_re]

/-- The trial map on the external direct sum, prior to projection. -/
def trial (W : Submodule ℂ F) : D × W →ₗ[ℂ] E :=
  S.dir.coprod (S.wave.comp W.subtype)

/-- Nonnegativity on the trial sum, with strict inequality for nonzero
wave data even when the Dirichlet component is at the endpoint. -/
theorem trial_energy (W : Submodule ℂ F) (hW : S.Positive W) (d : D) (w : W) :
    0 ≤ (S.B (S.trial W (d, w)) (S.trial W (d, w))).re ∧
      (w ≠ 0 → 0 < (S.B (S.trial W (d, w)) (S.trial W (d, w))).re) := by
  change 0 ≤ (S.B (S.dir d + S.wave w) (S.dir d + S.wave w)).re ∧
    (w ≠ 0 → 0 < (S.B (S.dir d + S.wave w) (S.dir d + S.wave w)).re)
  rw [S.energy_add]
  by_cases hw : w = 0
  · subst w
    simp [S.dir_nonneg]
  · have hp := add_pos_of_nonneg_of_pos (S.dir_nonneg d) (hW w hw)
    exact ⟨hp.le, fun _ => hp⟩

/-- Every finite or infinite positive subspace works. Strict positivity
eliminates the wave component, leaving only the Dirichlet endpoint argument. -/
theorem projected_injective (W : Submodule ℂ F) (hW : S.Positive W) :
    Function.Injective (S.proj.comp (S.trial W)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨d, w⟩ h
  change S.proj (S.dir d + S.wave w) = 0 at h
  have hn := S.ker_nonpos _ h
  have hw : w = 0 := by
    by_contra hw
    exact (not_lt_of_ge hn) ((S.trial_energy W hW d w).2 hw)
  subst w
  rw [Submodule.coe_zero, map_zero, add_zero] at h
  exact Prod.ext (S.dir_eq_zero_of_projected_zero h) rfl

/-- In particular the sum is direct. -/
theorem trial_injective (W : Submodule ℂ F) (hW : S.Positive W) :
    Function.Injective (S.trial W) :=
  fun _ _ h => S.projected_injective W hW (congrArg S.proj h)

/-- In particular wave synthesis is faithful on any strictly positive subspace. -/
theorem wave_injective (W : Submodule ℂ F) (hW : S.Positive W) :
    Function.Injective (S.wave.comp W.subtype) := by
  intro u v h
  have h' : S.trial W (0, u) = S.trial W (0, v) := by
    rw [trial, LinearMap.coprod_apply, LinearMap.coprod_apply]
    exact congrArg (S.dir 0 + ·) h
  exact congrArg Prod.snd (S.trial_injective W hW h')

/-- Finite-rank form of the index comparison for each positive subspace. -/
theorem finrank_bound [FiniteDimensional ℂ D] [FiniteDimensional ℂ N]
    (W : Submodule ℂ F) [FiniteDimensional ℂ W] (hW : S.Positive W) :
    Module.finrank ℂ D + Module.finrank ℂ W ≤ Module.finrank ℂ N := by
  rw [← Module.finrank_prod]
  exact LinearMap.finrank_le_finrank_of_injective (S.projected_injective W hW)

/-- The strict positive index of the sphere form, allowing infinite rank. -/
def positiveIndex : ℕ∞ :=
  ⨆ (W : Submodule ℂ F) (_ : S.Positive W), (Module.rank ℂ W).toENat

/-- Equation (2.2) also when the strict Neumann spectral projection has infinite
rank. The Dirichlet count is finite. No maximizing subspace is required. -/
theorem index_bound [FiniteDimensional ℂ D] :
    S.positiveIndex ≤ (Module.rank ℂ N).toENat - (Module.finrank ℂ D : ℕ∞) := by
  refine iSup_le fun W => iSup_le fun hW => ENat.le_sub_of_add_le_left (by simp) ?_
  have h := (S.proj.comp (S.trial W)).lift_rank_le_of_injective (S.projected_injective W hW)
  simpa only [Cardinal.toENat_lift, rank_prod, map_add, ← Module.finrank_eq_rank ℂ D,
    Cardinal.toENat_nat] using Cardinal.enat_gc.monotone_u h

end IndexSystem

/-- A concrete comparison for one finite positive subspace. All three ranks
are computed from the displayed complex vector spaces. -/
structure IndexWitness (a b n : ℕ) where
  D : Type
  F : Type
  N : Type
  E : Type
  [dAdd : AddCommGroup D]
  [dMod : Module ℂ D]
  [fAdd : AddCommGroup F]
  [fMod : Module ℂ F]
  [nAdd : AddCommGroup N]
  [nMod : Module ℂ N]
  [eAdd : AddCommGroup E]
  [eMod : Module ℂ E]
  system : IndexSystem D F N E
  W : Submodule ℂ F
  positive : system.Positive W
  [dFinite : FiniteDimensional ℂ D]
  [wFinite : FiniteDimensional ℂ W]
  [nFinite : FiniteDimensional ℂ N]
  dir_rank : Module.finrank ℂ D = a
  wave_rank : Module.finrank ℂ W = b
  low_rank : Module.finrank ℂ N = n

/-- The dimensions `a`, `b` and `n` are those of `D`, the positive trial space `W`
and `N` in a common index witness. -/
def IndexData (a b n : ℕ) : Prop := Nonempty (IndexWitness a b n)

/-- Build the numerical interface directly from any finite positive subspace. -/
theorem IndexSystem.indexData {D F N E : Type} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ D] [FiniteDimensional ℂ N]
    (S : IndexSystem D F N E) (W : Submodule ℂ F) [FiniteDimensional ℂ W]
    (hW : S.Positive W) :
    IndexData (Module.finrank ℂ D) (Module.finrank ℂ W) (Module.finrank ℂ N) :=
  ⟨{ D := D, F := F, N := N, E := E, system := S, W := W, positive := hW,
     dir_rank := rfl, wave_rank := rfl, low_rank := rfl }⟩

/-- Equation (2.2) of §2 for every finite-dimensional positive trial space. -/
theorem IndexData.bound {a b n : ℕ} (h : IndexData a b n) : a + b ≤ n := by
  obtain ⟨⟨D, F, N, E, S, W, hW, rfl, rfl, rfl⟩⟩ := h
  exact S.finrank_bound W hW

end Gap
