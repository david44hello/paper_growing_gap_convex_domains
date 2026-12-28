-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
namespace Gap
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise
open scoped ENNReal

/-- The inverse-square series is bounded by a telescoping series. -/
theorem schur_inv_sq_tsum_le :
    (∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2)) ≤
      ENNReal.ofReal 2 := by
  let u (k : ℕ) : ℝ := 2 / ((k : ℝ) + 1)
  have hstep (k : ℕ) :
      1 / ((k : ℝ) + 1) ^ 2 ≤ u k - u (k + 1) := by
    simp only [u, Nat.cast_add, Nat.cast_one]
    field_simp
    ring_nf
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ k ∈ Finset.range N, (u k - u (k + 1)) :=
      Finset.sum_le_sum fun k _ => hstep k
    _ = u 0 - u N := Finset.sum_range_sub' u N
    _ ≤ u 0 := sub_le_self _ (by unfold u; positivity)
    _ = 2 := by norm_num [u]

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {n : ℕ} {A : ℝ}

/-- Polynomial ball growth controls the lower integral of the Schur kernel.
Measurable hulls allow an arbitrary measurable space structure on `X`. -/
theorem schur_row_lintegral_le_of_ball_growth (x : X)
    (hball : ∀ r : ℝ, 0 < r → μ.real (Metric.ball x r) ≤ A * r ^ n) :
    (∫⁻ y, ENNReal.ofReal ((1 + dist x y)⁻¹ ^ (n + 2)) ∂μ) ≤
      ENNReal.ofReal (2 * A) := by
  let r (k : ℕ) : ℝ := (k : ℝ) + 1
  have hr (k : ℕ) : 0 < r k := by
    unfold r
    positivity
  let B (k : ℕ) : Set X := toMeasurable μ (Metric.ball x (r k))
  have hB (k : ℕ) : MeasurableSet (B k) :=
    measurableSet_toMeasurable μ _
  let F (k : ℕ) : X → ℝ≥0∞ :=
    (B k).indicator (fun _ => ENNReal.ofReal ((r k)⁻¹ ^ (n + 2)))
  have hF (k : ℕ) : AEMeasurable (F k) μ := by
    unfold F
    exact (measurable_const.indicator (hB k)).aemeasurable
  -- Each ball contributes at most A / (k + 1)².
  have hterm (k : ℕ) :
      (∫⁻ y, F k y ∂μ) ≤
        ENNReal.ofReal (1 / (r k) ^ 2) * ENNReal.ofReal A := by
    have hk := hr k
    calc
      _ = ENNReal.ofReal ((r k)⁻¹ ^ (n + 2)) * μ (B k) :=
        lintegral_indicator_const (hB k) _
      _ ≤ _ := by
        unfold B
        rw [measure_toMeasurable,
          ← ofReal_measureReal (measure_ne_top μ (Metric.ball x (r k))),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (r k)⁻¹ ^ (n + 2) * (A * (r k) ^ n) :=
            mul_le_mul_of_nonneg_left (hball (r k) hk) (by positivity)
          _ = 1 / (r k) ^ 2 * A := by
            rw [pow_add, inv_pow, inv_pow, one_div, mul_comm A,
              mul_mul_mul_comm, inv_mul_cancel₀ (pow_ne_zero n hk.ne'), one_mul]
  -- The term indexed by the integer part of the distance dominates the kernel.
  have hdom (y : X) :
      ENNReal.ofReal ((1 + dist x y)⁻¹ ^ (n + 2)) ≤ ∑' k, F k y := by
    let k : ℕ := ⌊dist x y⌋₊
    have hymem : y ∈ B k :=
      subset_toMeasurable μ (Metric.ball x (r k))
        (Metric.mem_ball'.2 (Nat.lt_floor_add_one (dist x y)))
    have hle : r k ≤ 1 + dist x y := by
      rw [add_comm (1 : ℝ)]
      exact add_le_add (Nat.floor_le (dist_nonneg (x := x) (y := y))) le_rfl
    refine le_trans ?_ (_root_.le_tsum (fun i => F i y) k)
    unfold F
    rw [Set.indicator_of_mem hymem]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (inv_nonneg.2 ((hr k).le.trans hle))
        (inv_anti₀ (hr k) hle) (n + 2))
  calc
    _ ≤ ∫⁻ y, ∑' k, F k y ∂μ := lintegral_mono hdom
    _ = ∑' k, ∫⁻ y, F k y ∂μ := lintegral_tsum hF
    _ ≤ ∑' k, ENNReal.ofReal (1 / (r k) ^ 2) * ENNReal.ofReal A :=
      _root_.tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal (2 * A) := by
      rw [ENNReal.tsum_mul_right, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right schur_inv_sq_tsum_le (by positivity)

/-- The Schur kernel is integrable whenever open sets are measurable. -/
theorem schur_row_integrable_of_ball_growth [OpensMeasurableSpace X] (x : X)
    (hball : ∀ r : ℝ, 0 < r → μ.real (Metric.ball x r) ≤ A * r ^ n) :
    Integrable (fun y => (1 + dist x y)⁻¹ ^ (n + 2)) μ := by
  have hc : Continuous (fun y : X => (1 + dist x y)⁻¹ ^ (n + 2)) := by
    have hd : Continuous (fun y : X => 1 + dist x y) :=
      continuous_const.add (continuous_const.dist continuous_id)
    exact (hd.inv₀ (fun y => by positivity)).pow _
  have hnn : 0 ≤ᵐ[μ] (fun y => (1 + dist x y)⁻¹ ^ (n + 2)) :=
    ae_of_all μ fun y => by positivity
  exact ⟨hc.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2
    ((schur_row_lintegral_le_of_ball_growth x hball).trans_lt ENNReal.ofReal_lt_top)⟩

/-- The Schur row bound at a fixed centre, with the absolute constant `2`. -/
theorem schur_row_integral_le_of_ball_growth (x : X)
    (hball : ∀ r : ℝ, 0 < r → μ.real (Metric.ball x r) ≤ A * r ^ n) :
    (∫ y, (1 + dist x y)⁻¹ ^ (n + 2) ∂μ) ≤ 2 * A := by
  have hA : 0 ≤ A := by
    simpa only [one_pow, mul_one] using
      (measureReal_nonneg.trans (hball 1 zero_lt_one))
  have hbound : 0 ≤ 2 * A := by positivity
  by_cases hi : Integrable (fun y => (1 + dist x y)⁻¹ ^ (n + 2)) μ
  · have hnn : 0 ≤ᵐ[μ] (fun y => (1 + dist x y)⁻¹ ^ (n + 2)) :=
      ae_of_all μ fun y => by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hbound,
      ofReal_integral_eq_lintegral_ofReal hi hnn]
    exact schur_row_lintegral_le_of_ball_growth x hball
  · rw [integral_undef hi]
    exact hbound

/-- Uniform Schur row estimate for polynomial decay from polynomial ball growth. -/
theorem uniform_schur_row_bound
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r →
      μ.real (Metric.ball x r) ≤ A * r ^ n) :
    ∀ x : X, (∫ y, (1 + dist x y)⁻¹ ^ (n + 2) ∂μ) ≤ 2 * A :=
  fun x => schur_row_integral_le_of_ball_growth x (hball x)

end Gap
