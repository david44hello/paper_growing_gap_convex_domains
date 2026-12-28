-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Reduced
public import TauCeti.Analysis.BoundedVariation.DeGiorgi
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal symmDiff

namespace Gap

/-- The factor normalizing Hausdorff measure to Euclidean volume in dimension `d - 1`. -/
def bvAlpha (d : ℕ) : ℝ :=
  Measure.addHaarScalarFactor (volume : Measure (Space (d - 1))) μH[(d - 1 : ℕ)]

theorem bvAlpha_pos (d : ℕ) : 0 < bvAlpha d :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr
    (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (d - 1)))

private theorem bv_surface_measure (d : ℕ) :
    (μHE[d - 1] : Measure (Space d)) = ENNReal.ofReal (bvAlpha d) • μH[(d - 1 : ℕ)] := by
  rw [Measure.euclideanHausdorffMeasure_def, bvAlpha, ENNReal.ofReal_coe_nnreal]
  exact ENNReal.smul_def _ _

/-- Pass from convergence on the closed unit ball at small radii to the open-ball
indicator error at large dilation factors. -/
private theorem tendsto_indicatorError_outerNormal {d : ℕ} (hd : 2 ≤ Module.finrank ℝ (Space d))
    {U : Set (Space d)} (hU : MeasurableSet U) {x : Space d}
    (hx : x ∈ TauCeti.reducedBoundary volume ⊤ U) :
    Tendsto (FixedPatch.indicatorError U x (TauCeti.outerNormal volume ⊤ U x)) atTop (𝓝 0) := by
  let n := TauCeti.outerNormal volume ⊤ U x
  have hhalf : FixedPatch.innerHalf 0 n = {y | ⟪y, n⟫ < 0} := by
    ext y
    change ⟪n, y - 0⟫ < 0 ↔ ⟪y, n⟫ < 0
    rw [sub_zero, real_inner_comm]
  have hclosed := TauCeti.tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter
    hd hx (isCompact_closedBall (0 : Space d) 1)
  have hball : Tendsto (fun r : ℝ => volume (ball (0 : Space d) 1 ∩
      (FixedPatch.blowUp U x r ∆ FixedPatch.innerHalf 0 n))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze (hclosed.comp tendsto_inv_atTop_nhdsGT_zero)
      (fun _ => bot_le) ?_
    intro r
    have hpre : FixedPatch.blowUp U x r = (fun y => x + r⁻¹ • y) ⁻¹' U := by
      ext y
      change r⁻¹ • y + x ∈ U ↔ x + r⁻¹ • y ∈ U
      rw [add_comm]
    dsimp only [Function.comp_apply]
    rw [hpre, hhalf]
    exact measure_mono fun _ hy => ⟨hy.2, ball_subset_closedBall hy.1⟩
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hball
  rw [ENNReal.toReal_zero] at hreal
  exact hreal.congr fun r => (FixedPatch.indicatorError_eq hU x n r).symm

/-- The reduced boundary with Euclidean surface measure and a measurable extension
of its outer unit normal to the whole space. -/
theorem bv_wall {d : ℕ} (hd : 2 ≤ d) {U : Set (Space d)} (hU : Domain U)
    (hp : TauCeti.perimeter volume ⊤ U < ⊤) :
    ∃ W : Boundary d, W.B = TauCeti.reducedBoundary volume ⊤ U ∧ W.B ⊆ closure U ∧
      (∀ x ∈ W.B, W.N x = TauCeti.outerNormal volume ⊤ U x) ∧
      W.measure (bvAlpha d) = (μHE[(d - 1 : ℕ)]).restrict W.B ∧
      (W.measure (bvAlpha d)).real univ = (TauCeti.perimeter volume ⊤ U).toReal ∧
      ∀ x ∈ W.B, Tendsto (FixedPatch.indicatorError U x (W.N x)) atTop (𝓝 0) := by
  classical
  let R := TauCeti.reducedBoundary volume ⊤ U
  have hR : MeasurableSet R := TauCeti.measurableSet_reducedBoundary
  have hsub : R ⊆ closure U := TauCeti.reducedBoundary_subset_frontier.trans frontier_subset_closure
  have hdim : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hn : 2 ≤ Module.finrank ℝ (Space d) := hd.trans_eq hdim.symm
  have hper : TauCeti.perimeter volume ⊤ U = μHE[d - 1] R := by
    simpa only [hdim] using
      TauCeti.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary (s := U) (Ω := ⊤) hn
        (locallyIntegrableOn_indicator_const hU.isOpen.measurableSet.nullMeasurableSet 1)
        (fun _ _ hK => ⟨⊤, hK, by simpa only [TauCeti.perimeter_def] using hp.ne⟩)
  have hfinite : μH[(d - 1 : ℕ)] R < ⊤ := by
    have h : μHE[d - 1] R < ⊤ := hper ▸ hp
    rw [bv_surface_measure, smul_apply, smul_eq_mul] at h
    exact ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr (bvAlpha_pos d)).ne'
  let i : Fin d := ⟨0, by omega⟩
  let e := EuclideanSpace.basisFun (Fin d) ℝ i
  let N := R.piecewise (TauCeti.outerNormal volume ⊤ U) (fun _ => e)
  have hN (x) (hx : x ∈ R) : N x = TauCeti.outerNormal volume ⊤ U x :=
    piecewise_eq_of_mem _ _ _ hx
  let W : Boundary d := {
    B := R
    N := N
    measurable := hR
    bounded := hU.bounded.closure.subset hsub
    finite := hfinite
    normal := TauCeti.measurable_outerNormal.piecewise hR measurable_const
    unit := by
      intro x
      by_cases hx : x ∈ R
      · rw [hN x hx]
        exact TauCeti.norm_outerNormal hx
      · rw [show N x = e from piecewise_eq_of_notMem _ _ _ hx]
        exact (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i
  }
  have hmeasure : W.measure (bvAlpha d) = (μHE[d - 1]).restrict W.B := by
    rw [Boundary.measure, bv_surface_measure, Measure.restrict_smul]
  refine ⟨W, rfl, hsub, hN, hmeasure, ?_, ?_⟩
  · rw [hmeasure, measureReal_def, Measure.restrict_apply_univ, hper]
  · intro x hx
    change Tendsto (FixedPatch.indicatorError U x (N x)) atTop (𝓝 0)
    rw [hN x hx]
    exact tendsto_indicatorError_outerNormal hn hU.isOpen.measurableSet hx

end Gap
