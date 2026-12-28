-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

noncomputable def K (f : E → ℂ) (p q : E) : ℂ :=
  ((1 - ⟪p, q⟫ : ℝ) : ℂ) * f (q - p)

theorem kernel_sq_integral_lower_bound
    {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℂ} {z₀ : E} {c r τ : ℝ}
    (hunit : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (hf : Continuous f)
    (hbdd : ∃ M : ℝ, ∀ z, ‖f z‖ ≤ M)
    (hc : 0 < c)
    (hr : r < τ / 2)
    (hz₀ : ‖z₀‖ = τ)
    (hdom : ENNReal.ofReal c • volume.restrict (Metric.ball z₀ r) ≤
      Measure.map (fun t : E × E => t.2 - t.1) (μ.prod μ)) :
    c * (τ ^ 2 / 8) ^ 2 *
        (∫ z in Metric.ball z₀ r, ‖f z‖ ^ 2) ≤
      ∫ t, ‖K f t.1 t.2‖ ^ 2 ∂μ.prod μ := by
  let D : E × E → E := fun t => t.2 - t.1
  let g : E → ℝ := fun z => (‖z‖ ^ 2 / 2) ^ 2 * ‖f z‖ ^ 2
  have hD : Continuous D := continuous_snd.sub continuous_fst
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hg₀ (z : E) : 0 ≤ g z :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpair : ∀ᵐ t ∂μ.prod μ, ‖t.1‖ = 1 ∧ ‖t.2‖ = 1 := by
    have hs : MeasurableSet {p : E | ‖p‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    have hs₂ : MeasurableSet {t : E × E | ‖t.1‖ = 1 ∧ ‖t.2‖ = 1} :=
      (hs.preimage measurable_fst).inter (hs.preimage measurable_snd)
    rw [ae_iff]
    change (μ.prod μ) ({t : E × E | ‖t.1‖ = 1 ∧ ‖t.2‖ = 1}ᶜ) = 0
    rw [Measure.prod_apply hs₂.compl]
    calc
      _ = ∫⁻ _p, 0 ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hunit] with p hp
        change μ {q : E | ¬ (‖p‖ = 1 ∧ ‖q‖ = 1)} = 0
        rw [← ae_iff]
        filter_upwards [hunit] with q hq
        exact ⟨hp, hq⟩
      _ = 0 := by simp
  have hgi : Integrable g (Measure.map D (μ.prod μ)) := by
    obtain ⟨M, hM⟩ := hbdd
    refine (integrable_map_measure hg.aestronglyMeasurable
      hD.measurable.aemeasurable).mpr ?_
    refine (integrable_const (μ := μ.prod μ) ((2 : ℝ) ^ 2 * M ^ 2)).mono'
      (hg.comp hD).aestronglyMeasurable ?_
    filter_upwards [hpair] with t ht
    change ‖g (D t)‖ ≤ (2 : ℝ) ^ 2 * M ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀ (D t))]
    have hd : ‖D t‖ ≤ 2 := by
      calc
        ‖D t‖ ≤ ‖t.2‖ + ‖t.1‖ := norm_sub_le _ _
        _ = 2 := by rw [ht.2, ht.1]; norm_num
    have hd₂ : ‖D t‖ ^ 2 / 2 ≤ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg (D t)) hd 2]
    exact mul_le_mul
      (pow_le_pow_left₀ (by positivity) hd₂ 2)
      (pow_le_pow_left₀ (norm_nonneg (f (D t))) (hM (D t)) 2)
      (sq_nonneg _) (sq_nonneg _)
  have hτ : 0 ≤ τ := by
    rw [← hz₀]
    exact norm_nonneg _
  have hweight (z : E) (hz : z ∈ Metric.ball z₀ r) :
      (τ ^ 2 / 8) ^ 2 ≤ (‖z‖ ^ 2 / 2) ^ 2 := by
    have hdist : ‖z₀ - z‖ < r := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.mem_ball.mp hz
    have htri : τ ≤ ‖z₀ - z‖ + ‖z‖ := by
      rw [← hz₀]
      simpa only [sub_add_cancel] using norm_add_le (z₀ - z) z
    have hlower : τ / 2 ≤ ‖z‖ := by linarith
    have hsq : (τ / 2) ^ 2 ≤ ‖z‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlower 2
    have hhalf : τ ^ 2 / 8 ≤ ‖z‖ ^ 2 / 2 := by
      calc
        τ ^ 2 / 8 = (τ / 2) ^ 2 / 2 := by ring
        _ ≤ ‖z‖ ^ 2 / 2 :=
          div_le_div_of_nonneg_right hsq (by norm_num)
    exact pow_le_pow_left₀ (by positivity) hhalf 2
  have hlocal (u : E → ℝ) (hu : Continuous u) :
      Integrable u (volume.restrict (Metric.ball z₀ r)) := by
    have hi : IntegrableOn u (Metric.closedBall z₀ r) volume :=
      hu.continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)
    exact hi.mono_set Metric.ball_subset_closedBall
  calc
    c * (τ ^ 2 / 8) ^ 2 * (∫ z in Metric.ball z₀ r, ‖f z‖ ^ 2) =
        c * (∫ z in Metric.ball z₀ r, (τ ^ 2 / 8) ^ 2 * ‖f z‖ ^ 2) := by
          rw [integral_const_mul, mul_assoc]
    _ ≤ c * (∫ z in Metric.ball z₀ r, g z) := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      refine integral_mono_ae
        (hlocal (fun z => (τ ^ 2 / 8) ^ 2 * ‖f z‖ ^ 2)
          (continuous_const.mul (hf.norm.pow 2)))
        (hlocal g hg) ?_
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
      exact mul_le_mul_of_nonneg_right (hweight z hz) (sq_nonneg _)
    _ = ∫ z, g z ∂(ENNReal.ofReal c • volume.restrict (Metric.ball z₀ r)) := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
    _ ≤ ∫ z, g z ∂(Measure.map D (μ.prod μ)) :=
      integral_mono_measure hdom (Eventually.of_forall hg₀) hgi
    _ = ∫ t, g (D t) ∂μ.prod μ :=
      integral_map hD.measurable.aemeasurable hg.aestronglyMeasurable
    _ = ∫ t, ‖K f t.1 t.2‖ ^ 2 ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hpair] with t ht
      have hchord : ‖t.2 - t.1‖ ^ 2 / 2 = 1 - ⟪t.1, t.2⟫ := by
        rw [norm_sub_sq_real, ht.2, ht.1]
        linarith [real_inner_comm t.1 t.2]
      simp only [g, D, K, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, hchord]

end Gap
