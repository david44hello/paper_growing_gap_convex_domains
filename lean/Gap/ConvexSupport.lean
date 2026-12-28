-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Gap.Analysis
public import Gap.FixedPatch

/-! # Supporting normals from the tangent half-space

The analytic input is the unit-ball indicator limit in the paper's tangent
formula. It already locates the base point on the frontier of a measurable
set. For an open convex set, positive dilations about a closure point are
nested. Any violation of support would then persist on a fixed open subset
of the unit ball. No bound on the domain or perimeter is used.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped InnerProductSpace symmDiff ENNReal Topology

namespace Gap
namespace FixedPatch

variable {d : ℕ} {U : Set (E d)} {x n : E d}

/-- A fixed positive volume of disagreement at all large scales contradicts
the indicator limit. Measurability converts the integral into a volume. -/
private theorem no_persistent_error (hU : MeasurableSet U)
    (hDG : Tendsto (indicatorError U x n) atTop (𝓝 0))
    {S : Set (E d)} (hpos : 0 < volume.real S)
    (hS : ∀ᶠ r in atTop, S ⊆ ball (0 : E d) 1 ∩ (blowUp U x r ∆ innerHalf 0 n)) :
    False := by
  obtain ⟨r, hsub, hr⟩ := (hS.and (hDG.eventually (gt_mem_nhds hpos))).exists
  change indicatorError U x n r < volume.real S at hr
  rw [indicatorError_eq hU] at hr
  exact hr.not_ge (measureReal_mono hsub
    (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne))

/-- In the original coordinates the unit test ball eventually fits into
any prescribed neighborhood of the base point. -/
private theorem eventually_maps_unit_ball {V : Set (E d)} (hV : V ∈ 𝓝 x) :
    ∀ᶠ r : ℝ in atTop, MapsTo (fun z => r⁻¹ • z + x) (ball (0 : E d) 1) V := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hV
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds hε)] with r hr hrε
  intro z hz
  apply hsub
  rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]
  rw [mem_ball, dist_zero_right] at hz
  exact (mul_lt_of_lt_one_right (inv_pos.mpr hr) hz).trans hrε

/-- A unit normal makes both halves of the test ball have positive volume.
At an exterior or interior point one entire half would be in error.
This argument requires only measurability of the original set. -/
theorem mem_frontier_of_indicatorError (hU : MeasurableSet U) (hn : ‖n‖ = 1)
    (hDG : Tendsto (indicatorError U x n) atTop (𝓝 0)) : x ∈ frontier U := by
  have hpos : 0 < volume.real (ball (0 : E d) 1) / 2 := half_pos (unitVol_pos d)
  have hhalf := half_ball (0 : E d) hn 1
  constructor
  · by_contra hx
    apply no_persistent_error hU hDG (S := ball (0 : E d) 1 ∩ innerHalf 0 n)
      (hhalf.1.symm ▸ hpos)
    have hv : (closure U)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx
    filter_upwards [eventually_maps_unit_ball hv] with r hr
    intro z hz
    exact ⟨hz.1, mem_symmDiff.mpr (.inr ⟨hz.2, fun hu => hr hz.1 (subset_closure hu)⟩)⟩
  · intro hx
    apply no_persistent_error hU hDG (S := ball (0 : E d) 1 \ innerHalf 0 n)
      (hhalf.2.symm ▸ hpos)
    filter_upwards [eventually_maps_unit_ball (mem_interior_iff_mem_nhds.mp hx)] with r hr
    intro z hz
    exact ⟨hz.1, mem_symmDiff.mpr (.inl ⟨hr hz.1, hz.2⟩)⟩

theorem mem_closure_of_indicatorError (hU : MeasurableSet U) (hn : ‖n‖ = 1)
    (hDG : Tendsto (indicatorError U x n) atTop (𝓝 0)) : x ∈ closure U :=
  (mem_frontier_of_indicatorError hU hn hDG).1

/-- A point in the smaller blow-up maps back at the larger scale to the
segment from the closure point to the original interior point, with positive
weight on the latter. -/
theorem blowUp_mono_of_convex (ho : IsOpen U) (hc : Convex ℝ U) (hx : x ∈ closure U)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) : blowUp U x r ⊆ blowUp U x s := by
  intro z hz
  have hs := hr.trans_le hrs
  have hi : x + r⁻¹ • z ∈ interior U := by
    rw [ho.interior_eq, add_comm]
    exact hz
  have ht : s⁻¹ * r ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos (inv_pos.mpr hs) hr, (inv_mul_le_iff₀ hs).mpr (by simpa using hrs)⟩
  have h := hc.add_smul_mem_interior' hx hi ht
  rw [ho.interior_eq, mul_smul, smul_inv_smul₀ hr.ne', add_comm] at h
  exact h

/-- After shrinking a violating displacement into the test ball, openness
gives a whole patch on the wrong side. The same patch lies in the error
set at every larger scale. If the base point is already known to lie in
the closure, no normalization of the normal is needed. -/
theorem support_of_indicatorError_of_mem_closure (ho : IsOpen U) (hc : Convex ℝ U)
    (hx : x ∈ closure U) (hDG : Tendsto (indicatorError U x n) atTop (𝓝 0)) :
    ∀ y ∈ closure U, ⟪n, y - x⟫_ℝ ≤ 0 := by
  intro y hy
  refine closure_minimal (t := {w | ⟪n, w - x⟫_ℝ ≤ 0}) ?_
    (isClosed_le (by fun_prop) continuous_const) hy
  intro w hw
  change ⟪n, w - x⟫_ℝ ≤ 0
  by_contra! hrev
  let r : ℝ := (‖w - x‖ + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let S := ball (0 : E d) 1 ∩ (blowUp U x r ∩ {z | 0 < ⟪n, z⟫_ℝ})
  have hopen : IsOpen (blowUp U x r) :=
    ho.preimage (show Continuous (fun z : E d => r⁻¹ • z + x) by fun_prop)
  have hS : IsOpen S := isOpen_ball.inter
    (hopen.inter (isOpen_lt continuous_const (by fun_prop)))
  have hne : S.Nonempty := by
    refine ⟨r • (w - x), ?_, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (inv_mul_lt_iff₀ (by positivity : 0 < ‖w - x‖ + 1)).mpr (by linarith)
    · change r⁻¹ • r • (w - x) + x ∈ U
      rwa [inv_smul_smul₀ hr.ne', sub_add_cancel]
    · change 0 < ⟪n, r • (w - x)⟫_ℝ
      rw [real_inner_smul_right]
      exact mul_pos hr hrev
  have hpos : 0 < volume.real S := ENNReal.toReal_pos (hS.measure_pos volume hne).ne'
    (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  apply no_persistent_error ho.measurableSet hDG hpos
  filter_upwards [eventually_ge_atTop r] with s hs
  rintro z ⟨hb, hu, hz⟩
  refine ⟨hb, mem_symmDiff.mpr (.inl ⟨blowUp_mono_of_convex ho hc hx hr hs hu, ?_⟩)⟩
  change ¬ ⟪n, z - 0⟫_ℝ < 0
  rw [sub_zero]
  exact hz.not_gt

/-- The unit-ball De Giorgi limit for a unit normal on an open convex set
gives the supporting inequality on the whole closure. -/
theorem support_of_indicatorError (ho : IsOpen U) (hc : Convex ℝ U) (hn : ‖n‖ = 1)
    (hDG : Tendsto (indicatorError U x n) atTop (𝓝 0)) :
    ∀ y ∈ closure U, ⟪n, y - x⟫_ℝ ≤ 0 :=
  support_of_indicatorError_of_mem_closure ho hc
    (mem_closure_of_indicatorError ho.measurableSet hn hDG) hDG

end FixedPatch
end Gap
