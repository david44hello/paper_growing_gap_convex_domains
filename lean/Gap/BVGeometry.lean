-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.BVPerimeter
public import Gap.BVWall
public import Gap.BVDivergence
public import Gap.BVProjection
public import Gap.ConvexSupport
public import TauCeti.Analysis.BoundedVariation.Convex
public import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace Gap

variable {d : ℕ} {U : Set (Space d)}

/-- The same reduced boundary and unit normal realize the distributional
perimeter, the divergence identity and the half-space limits. -/
theorem bv_reduced (hd : 2 ≤ d) (hU : Domain U)
    (hp : TauCeti.perimeter volume ⊤ U < ⊤) :
    ∃ W : Boundary d, Reduced U (bvAlpha d) W ∧
      W.measure (bvAlpha d) =
        (μHE[d-1]).restrict (TauCeti.reducedBoundary volume ⊤ U) ∧
      ∀ x ∈ TauCeti.reducedBoundary volume ⊤ U, W.N x = TauCeti.outerNormal volume ⊤ U x := by
  obtain ⟨W,hB,hcl,hN,hmeas,htotal,htan⟩ := bv_wall hd hU hp
  rw [hB] at hmeas hN
  refine ⟨W,⟨hcl,?_,?_,htan⟩,hmeas,hN⟩
  · rwa [area, variation_eq_perimeter hU.isOpen.measurableSet]
  · intro v f hf
    rw [hmeas, ← bv_divergence hd hU hp v f hf]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary] with x hx
    rw [hN x hx]

theorem bv_fixed_surface (hd : 2 ≤ d) (hU : Domain U) (hP : variation U < ⊤) :
    FixedSurfaceInput U (bvAlpha d) := by
  rw [variation_eq_perimeter hU.isOpen.measurableSet] at hP
  obtain ⟨_,h,_,_⟩ := bv_reduced hd hU hP
  exact h.fixed hd

/-- On convex domains the tangent half-space determines a supporting
plane. Integrating over the same boundary also gives the chord count. -/
theorem bv_convex_surface (hd : 2 ≤ d) : ConvexSurfaceInput d (bvAlpha d) := by
  intro U hu
  obtain ⟨hU,hc⟩ := hu
  have hp : TauCeti.perimeter volume ⊤ U < ⊤ := hc.perimeter_lt_top hU.bounded
  obtain ⟨W,hw,hmeas,hN⟩ := bv_reduced hd hU hp
  have hs (x) (hx : x ∈ W.B) :=
    FixedPatch.support_of_indicatorError_of_mem_closure hU.isOpen hc (hw.contained hx)
      (hw.tangent x hx)
  refine ⟨W,hw.represents,fun x hx y hy => hs x hx y (hw.contained hy),?_,?_⟩
  · exact (W.carried _).mono fun x hx y hy => hs x hx y (subset_closure hy)
  · rw [hmeas]
    exact bv_projection hd hU hc hp W.normal hN

/-- The isoperimetric inequality for the variational perimeter of a bounded
nonempty open convex set, with the Euclidean unit-ball volume. -/
theorem bv_isoperimetric (U : Set (Space d)) (hU : Domain U) (hc : Convex ℝ U) :
    (d:ℝ) * shiftOmega d ^ (1/(d:ℝ)) * (vol U) ^ (1-1/(d:ℝ)) ≤ area U := by
  have h := hU.isOpen.measurableSet.nullMeasurableSet.mul_volume_real_rpow_mul_le_perimeter_toReal
    hU.bounded.measure_lt_top.ne (hU.isOpen.measure_pos volume hU.nonempty).ne'
    (hc.perimeter_lt_top hU.bounded).ne
  rw [area, variation_eq_perimeter hU.isOpen.measurableSet]
  simpa only [shiftOmega, Space, vol, finrank_euclideanSpace_fin, one_div] using h

end Gap
