-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Orbit

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Gap
namespace Orbit

/-- The integral of a derivative along the motion vanishes. Joint smoothness
gives domination on a time neighbourhood times `S`, while measure preservation
makes the integral constant. No group law for the motion is needed. -/
private theorem integral_diff_eq_zero {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (F : Frame μ ι) {S : Set X} (hs : IsCompact S) (hm : ∀ᵐ x ∂μ, x ∈ S)
    (i : ι) {h : X → ℂ} (hh : ContDiff ℝ ∞ h) :
    (∫ x, diff F i h x ∂μ) = 0 := by
  let H : ℝ → X → ℂ := fun t x => h (F.act i t x)
  have hH : ContDiffOn ℝ 1 H.uncurry (univ ×ˢ S) :=
    ((hh.comp (F.smooth i)).of_le (by simp)).contDiffOn
  have hD := hasFDerivAt_integral_of_contDiffOn (μ := μ) (f := H)
    (univ_mem : univ ∈ 𝓝 (0 : ℝ)) hs (measure_ne_top μ S) Subset.rfl hH
  -- Integrability of the partial derivative lets us evaluate its integral at 1.
  have hI : IntegrableOn (fun x => fderiv ℝ (fun t => H t x) 0) S μ := by
    apply ContinuousOn.integrableOn_compact hs
    exact (hH.fderiv_left isOpen_univ (n := 0)).continuousOn.uncurry_left
      (f := fun t x => fderiv ℝ (fun s => H s x) t) 0 (mem_univ _)
  unfold IntegrableOn at hI
  -- Use full measure of S before applying invariance of μ under each motion.
  simp only [Measure.restrict_eq_self_of_ae_mem hm] at hD hI
  have hinv : (fun t => ∫ x, H t x ∂μ) = fun _ => ∫ x, h x ∂μ := by
    funext t
    change (∫ x, h (F.act i t x) ∂μ) = _
    rw [← integral_map (F.preserve i t).measurable.aemeasurable
      hh.continuous.aestronglyMeasurable, (F.preserve i t).map_eq]
  rw [hinv] at hD
  have hzero := hD.unique (hasFDerivAt_const _ _)
  have heval := DFunLike.congr_fun hzero (1 : ℝ)
  rw [ContinuousLinearMap.integral_apply hI] at heval
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) heval
  -- At time zero the trajectory starts at x with velocity F.vf i x.
  have hx : HasDerivAt (fun t => H t x) (diff F i h x) 0 :=
    (hh.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (F.deriv i x) (F.at_zero i x).symm
  exact hx.deriv.symm

/-- Integration by parts for a generator of a measure-preserving motion.
The compact set only needs to carry the measure. -/
theorem ibp {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (F : Frame μ ι)
    {S : Set X} (hs : IsCompact S) (hm : ∀ᵐ x ∂μ, x ∈ S)
    (i : ι) {f g : X → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x, f x * diff F i g x ∂μ) = -(∫ x, diff F i f x * g x ∂μ) := by
  apply eq_neg_of_add_eq_zero_left
  have hc {h : X → ℂ} (hh : ContDiff ℝ ∞ h) : Continuous (diff F i h) :=
    (hh.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk (F.vf_smooth i).continuous)
  have hi {h : X → ℂ} (hh : Continuous h) : Integrable h μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hm]
    exact hh.continuousOn.integrableOn_compact hs
  -- Both summands of the product rule are integrable separately.
  rw [← integral_add (hi (hf.continuous.fun_mul (hc hg))) (hi ((hc hf).fun_mul hg.continuous))]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    (integral_diff_eq_zero F hs hm i (hf.mul hg))
  unfold diff
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  exact congrArg (fun z => f x * diff F i g x + z) (mul_comm (diff F i f x) (g x))

end Orbit
end Gap
