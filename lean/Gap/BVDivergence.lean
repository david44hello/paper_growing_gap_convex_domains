-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Reduced
public import TauCeti.Analysis.BoundedVariation.DeGiorgi
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Gap

variable {d : ℕ} {U : Set (Space d)}

/-- Finite surface measure and the scalar Gauss–Green formula. The cutoff leaves
the field unchanged near the closure, including on the reduced boundary. -/
private theorem bv_divergence_real (hd : 2 ≤ d) (hU : Domain U)
    (hp : TauCeti.perimeter volume ⊤ U < ⊤) :
    μHE[d - 1] (TauCeti.reducedBoundary volume ⊤ U) < ⊤ ∧
    ∀ (v : Space d) (g : Space d → ℝ), ContDiff ℝ 1 g →
      (∫ x in TauCeti.reducedBoundary volume ⊤ U,
        ⟪v, TauCeti.outerNormal volume ⊤ U x⟫ * g x ∂μHE[d - 1]) =
        ∫ x in U, fderiv ℝ g x v := by
  have hdim : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hn : 2 ≤ Module.finrank ℝ (Space d) := hdim.symm ▸ hd
  have hu : LocallyIntegrableOn (U.indicator (1 : Space d → ℝ))
      (⊤ : TopologicalSpace.Opens (Space d)) volume :=
    locallyIntegrableOn_indicator_const hU.isOpen.measurableSet.nullMeasurableSet 1
  have hfin : ∀ K, IsCompact K → K ⊆ (⊤ : TopologicalSpace.Opens (Space d)) →
      ∃ V : TopologicalSpace.Opens (Space d), K ⊆ (V : Set (Space d)) ∧
        TauCeti.totalVariationOn volume V (U.indicator 1) ≠ ⊤ :=
    fun _ _ hK => ⟨⊤, hK, by simpa only [TauCeti.perimeter_def] using hp.ne⟩
  constructor
  · have h := TauCeti.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary hn hu hfin
    rw [hdim] at h
    rwa [← h]
  intro v g hg
  obtain ⟨χ, hχ, -, hχone, hc, -⟩ :=
    hU.bounded.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
      (subset_univ _)
  let φ := fun x => (χ x * g x) • v
  have hφ : ContDiff ℝ 1 φ := ((hχ.of_le (by simp)).mul hg).smul contDiff_const
  have hcomp : HasCompactSupport φ :=
    (hc.mul_right (f' := g)).smul_right (f' := fun _ => v)
  have heq (x) (hx : x ∈ closure U) : φ =ᶠ[𝓝 x] fun y => g y • v := by
    filter_upwards [hχone x hx] with y hy
    simp only [φ, hy, one_mul]
  have hgg := TauCeti.integral_trace_fderiv_mul_indicator_eq_setIntegral_inner_outerNormal
    hn hu hfin hφ hcomp (subset_univ _)
  rw [hdim] at hgg
  refine Eq.trans ?_ (hgg.symm.trans ?_)
  · apply setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary
    intro x hx
    dsimp only
    rw [(heq x (TauCeti.reducedBoundary_subset_frontier hx).1).self_of_nhds,
      real_inner_smul_left, mul_comm]
  · rw [← integral_indicator hU.isOpen.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, Pi.one_apply, mul_one, indicator_of_mem hx,
        (heq x (subset_closure hx)).fderiv_eq, fderiv_smul_const (hg.differentiable_one x)]
      exact LinearMap.trace_smulRight (fderiv ℝ g x).toLinearMap v
    · rw [indicator_of_notMem hx, mul_zero, indicator_of_notMem hx]

private theorem bv_flux_integrable (hU : Domain U)
    (hfinite : μHE[d - 1] (TauCeti.reducedBoundary volume ⊤ U) < ⊤)
    (v : Space d) {f : Space d → ℂ} (hf : Continuous f) :
    IntegrableOn (fun x => (⟪v, TauCeti.outerNormal volume ⊤ U x⟫ : ℂ) * f x)
      (TauCeti.reducedBoundary volume ⊤ U) μHE[d - 1] := by
  obtain ⟨C, hC⟩ := hU.bounded.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine IntegrableOn.of_bound hfinite ?_ (‖v‖ * C) ?_
  · have hm : Measurable (TauCeti.outerNormal volume ⊤ U) := TauCeti.measurable_outerNormal
    exact ((Complex.continuous_ofReal.measurable.comp
      (hm.const_inner (𝕜 := ℝ) (c := v))).mul hf.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem TauCeti.measurableSet_reducedBoundary] with x hx
    rw [norm_mul, Complex.norm_real]
    refine mul_le_mul ?_ (hC x (TauCeti.reducedBoundary_subset_frontier hx).1)
      (norm_nonneg _) (norm_nonneg _)
    exact (norm_inner_le_norm _ _).trans (by rw [TauCeti.norm_outerNormal hx, mul_one])

/-- Gauss–Green in a constant direction for complex-valued C¹ functions on a
bounded open set of finite perimeter. -/
theorem bv_divergence {d : ℕ} (hd : 2 ≤ d) {U : Set (Space d)} (hU : Domain U)
    (hp : TauCeti.perimeter volume ⊤ U < ⊤) (v : Space d)
    (f : Space d → ℂ) (hf : ContDiff ℝ 1 f) :
    (∫ x in TauCeti.reducedBoundary volume ⊤ U,
      (⟪v, TauCeti.outerNormal volume ⊤ U x⟫ : ℂ) * f x ∂μHE[(d - 1 : ℕ)]) =
      ∫ x in U, fderiv ℝ f x v := by
  obtain ⟨hfinite, hreal⟩ := bv_divergence_real hd hU hp
  have hboundary := bv_flux_integrable hU hfinite v hf.continuous
  have hD : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hinterior : IntegrableOn (fun x => fderiv ℝ f x v) U volume :=
    (hD.continuousOn.integrableOn_compact hU.bounded.isCompact_closure).mono_set subset_closure
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro L
  rw [← L.integral_comp_comm hboundary, ← L.integral_comp_comm hinterior]
  simp only [← Complex.real_smul, map_smul, smul_eq_mul]
  refine (hreal v (L ∘ f) (L.contDiff.comp hf)).trans ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x L.differentiableAt (hf.differentiable_one x), ContinuousLinearMap.fderiv]
  rfl

end Gap
