-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Dilation
public import Gap.Shift
public import Gap.Waves
public import Gap.Overlap
public import Gap.FourierCap
public import Gap.PositiveModes

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d n : ℕ} {U : Set (Space d)}

/-- Normalized functions vanishing almost everywhere off `U`, with a time-one
heat kernel diagonal sum and an L² translation estimate for each function. -/
structure DirichletModes (U : Set (Space d)) where
  u : ℕ → Space d → ℂ
  mem : ∀ i, MemLp (u i) 2 volume
  support : ∀ i, ∀ᵐ x, x ∉ U → u i x = 0
  norm : ∀ i, lpNorm (u i) 2 volume = 1
  diagonal : ∀ᵐ x, HasSum
    (fun i => Real.exp (-HeatDomain.eigenvalue U i) * ‖u i x‖^2)
    (HeatDomain.kernel U 1 x x)
  translation : ∀ i z, lpNorm (fun x => u i x - u i (x-z)) 2 volume ≤
    ‖z‖ * Real.sqrt (HeatDomain.eigenvalue U i)

/-- The pointwise upper bound of the spectral theorem, evaluated on waves. -/
structure LowModes (U : Set (Space d)) (n : ℕ) where
  S : Submodule ℂ (Waves.Mode U)
  [finite : FiniteDimensional ℂ S]
  rank : Module.finrank ℂ S = n
  projection : ∀ hV : volume U < ⊤, ∀ p ∈ Metric.ball (0 : Space d) 1,
    Waves.form U (Waves.wave p) ≤ ‖S.orthogonalProjectionOnto (Waves.waveL2 hV p)‖ ^ 2

theorem LowModes.count_le (h : LowModes U n) (hU : Domain U) :
    Waves.neumannConstant d * vol U ≤ (n : ℝ) := by
  let : FiniteDimensional ℂ h.S := h.finite
  have hb := Waves.neumann_lower_of_form hU.isOpen.measurableSet
    hU.bounded.measure_lt_top h.S (h.projection _)
  rwa [h.rank] at hb

theorem eigenvalue_of_count (hd : 2 ≤ d) (hU : Domain U)
    (i : Fin (closedCount U 1)) : HeatDomain.eigenvalue U i.val ≤ 1 := by
  by_contra! hi
  have hm := HeatDomain.eigenvalue_monotone (show 1 ≤ d by omega) hU.isOpen hU.nonempty
  have hb : closedCount U 1 ≤ i.val := by
    have heq : closedCount U 1 = {j | HeatDomain.eigenvalue U j ≤ 1}.ncard := by
      simp [closedCount, HeatDomain.count, hU.nonempty.ne_empty]
    refine heq.le.trans ?_
    have hs : {j | HeatDomain.eigenvalue U j ≤ 1} ⊆ Set.Iio i.val :=
      fun j hj => show j < i.val from lt_of_not_ge fun he => hi.not_ge ((hm he).trans hj)
    simpa using Set.ncard_le_ncard hs (Set.finite_Iio i.val)
  exact (not_lt_of_ge hb) i.isLt

theorem DirichletModes.overlap (m : DirichletModes U) (hd : 2 ≤ d) (hU : Domain U)
    (z : Space d) (hz : ‖z‖ ≤ 1) :
    (closedCount U 1 : ℝ) ≤ 2 * heatConstant d * volume.real (U ∩ (z +ᵥ U)) := by
  have hpeak (x : Space d) : HeatDomain.kernel U 1 x x ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) := by
    simpa using HeatDomain.kernel_le_peak U one_pos x x
  have hdensity := heatDensity_fin_le_ae (u := m.u)
    (HeatDomain.eigenvalue_nonneg (show 1 ≤ d by omega) hU.isOpen hU.nonempty)
    (eigenvalue_of_count hd hU) (m.diagonal.mono fun _ h => h.summable)
    (m.diagonal.mono fun _ h => h.tsum_eq) (ae_of_all _ hpeak)
  refine overlap_of_unit_modes (u := fun i : Fin (closedCount U 1) => m.u i)
    hU.isOpen.measurableSet hU.bounded.measure_lt_top.ne
    (fun i => m.mem i) (fun i => m.support i) (fun i => m.norm i) hdensity ?_ z hz
  intro y hy i
  exact (m.translation i y).trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hy).trans
    (by simpa using Real.sqrt_le_sqrt (eigenvalue_of_count hd hU i)))

theorem slab_phase {v : Space d} {a H τ : ℝ} (ht : 0 < τ) (hH : 2*τ*H < 1)
    (hw : ∀ x ∈ U, a ≤ ⟪v,x⟫ ∧ ⟪v,x⟫ ≤ a + H)
    (x : Space d) (hx : x ∈ U) (y : Space d) (hy : y ∈ U) :
    |⟪τ • v, x-y⟫| ≤ 1 := by
  rw [real_inner_smul_left, inner_sub_right, abs_mul, abs_of_pos ht]
  have hsub : |⟪v,x⟫ - ⟪v,y⟫| ≤ H :=
    abs_le.mpr ⟨by linarith [hw x hx, hw y hy], by linarith [hw x hx, hw y hy]⟩
  exact (mul_le_mul_of_nonneg_left hsub ht.le).trans (by linarith)

/-- One Fourier ball works uniformly for all orientations of all slabs of width H. -/
theorem cap_mass (hd : 2 ≤ d) {H τ r : ℝ} (ht : 0 < τ) (hH : 2*τ*H < 1)
    (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set (Space d), Domain U → DirichletModes U →
      ∀ v : Space d, ∀ a : ℝ, (∀ x ∈ U, a ≤ ⟪v,x⟫ ∧ ⟪v,x⟫ ≤ a + H) →
      C * closedCount U 1 ≤ ∫ ξ in Metric.ball (τ • v) r, ‖X U ξ‖^2 := by
  obtain ⟨c,hc,h⟩ := fourier_cap_of_overlap d hr
  have hpos := heatConstant_pos d
  refine ⟨c/(2*heatConstant d), by positivity, ?_⟩
  intro U hU m v a hw
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (2*heatConstant d)]
  exact h U hU.bounded hU.isOpen _ (slab_phase ht hH hw)
    _ _ (by positivity) (m.overlap hd hU)

end Gap
