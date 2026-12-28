-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Slab
public import Gap.KernelForm

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

open PlaneWave

theorem trace_law (d : ℕ) : TraceLaw d := by
  intro U μ hU hd R
  let : IsFiniteMeasure μ := hd.finite
  exact R.trace_of_coefficients hU hd.norm
    (fun i => (continuous_inner_aLp_neg (R.basis i)).aestronglyMeasurable)
    (fun j i => (continuous_inner_bLp_neg hd.norm (R.basis i) j).aestronglyMeasurable)
    (quadratic_re_eq_integral hU.bounded hd.norm)

end Gap
