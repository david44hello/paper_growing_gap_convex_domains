-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Gap.Analysis

/-!
# Half-space flux after tangential Fourier inversion

Here `m = d - 1`, `w` is the radial profile and `b` is the normal cutoff.
The starting point is the diagonal `q' = p' = y` with inversion factor
`(2π)^m`. The divergence theorem, surface parametrization and Fourier
inversion leading to this expression are outside the scope of this file.
-/

@[expose] public section

namespace Gap

open MeasureTheory

noncomputable section

variable {m : ℕ} {w b : ℝ → ℝ}

/-- Absolute normal coordinate above the projected point `y` in the open unit ball. -/
def fluxHeight (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (1 - ‖y‖ ^ 2)

theorem fluxHeight_pos {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Metric.ball 0 1) :
    0 < fluxHeight y := by
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg y])

/-- Contribution of one ordered pair of opposite hemispheres after cancellation. -/
def fluxDensity (w b : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  w (2 * fluxHeight y) * b (fluxHeight y) ^ 2

/-- The half-space constant `c_*` in §4, in its reduced form after Fourier inversion.
The factor two counts the two orders of the opposite hemispheres. -/
def halfSpaceFlux (m : ℕ) (w b : ℝ → ℝ) : ℝ :=
  2 * (2 * Real.pi) ^ m *
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, fluxDensity w b y

/-! ## The four diagonal contributions -/

/-- At equal tangential coordinates the chord length is `|t - s|`. Here `s,t` are
the signed normal coordinates. The denominator includes the factor four from
`T` and the two surface measure denominators `|s|` and `|t|`. -/
def fluxPair (w b : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (t - s) ^ 2 / (4 * |s| * |t|) * w |t - s| * b s * b t

theorem fluxPair_same (w b : ℝ → ℝ) (s : ℝ) : fluxPair w b s s = 0 := by
  simp [fluxPair]

theorem fluxPair_opposite (w : ℝ → ℝ) (hb : Function.Even b) {s : ℝ} (hs : s ≠ 0) :
    fluxPair w b s (-s) = w (2 * |s|) * b s ^ 2 := by
  have hsq : (2 * s) ^ 2 = 4 * |s| * |s| := by
    rw [mul_assoc, ← sq, sq_abs]
    ring
  rw [fluxPair, show -s - s = -(2 * s) by ring, neg_sq, abs_neg, abs_neg, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num), hb s, hsq, div_self (by positivity)]
  ring

/-- Before cancellation, with `true` denoting the upper hemisphere for each point. -/
def fluxDiagonalTerm (w b : ℝ → ℝ) (p q : Bool) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  fluxPair w b (if p then fluxHeight y else -fluxHeight y)
    (if q then fluxHeight y else -fluxHeight y)

theorem fluxDiagonalTerm_eq (w : ℝ → ℝ) (hb : Function.Even b) (p q : Bool)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Metric.ball 0 1) :
    fluxDiagonalTerm w b p q y = if p = q then 0 else fluxDensity w b y := by
  have h := fluxHeight_pos hy
  have h₁ := fluxPair_opposite w hb h.ne'
  have h₂ := fluxPair_opposite w hb (neg_ne_zero.mpr h.ne')
  rw [neg_neg, abs_neg, hb _, abs_of_pos h] at h₂
  rw [abs_of_pos h] at h₁
  cases p <;> cases q <;> simp [fluxDiagonalTerm, fluxPair_same, h₁, h₂, fluxDensity]

/-- Evenness alone reduces the four amplitude integrals to the stated constant. -/
theorem halfSpaceFlux_eq_diagonal_sum (m : ℕ) (w : ℝ → ℝ) (hb : Function.Even b) :
    halfSpaceFlux m w b = (2 * Real.pi) ^ m *
      ∑ p : Bool, ∑ q : Bool, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        fluxDiagonalTerm w b p q y := by
  unfold halfSpaceFlux
  set B := Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1
  have heq (p q : Bool) : (∫ y in B, fluxDiagonalTerm w b p q y) =
      ∫ y in B, if p = q then 0 else fluxDensity w b y :=
    setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ hy =>
      fluxDiagonalTerm_eq w hb p q hy
  simp [heq]
  ring

/-! ## Strict positivity of the reduced integral -/

theorem continuous_fluxDensity (hw : Continuous w) (hb : Continuous b) :
    Continuous (fluxDensity (m := m) w b) := by
  unfold fluxDensity fluxHeight
  fun_prop

theorem integrableOn_fluxDensity (m : ℕ) (hw : Continuous w) (hb : Continuous b) :
    IntegrableOn (fluxDensity w b) (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  exact ((continuous_fluxDensity hw hb).continuousOn.integrableOn_compact
    (isCompact_closedBall _ 1)).mono_set Metric.ball_subset_closedBall

/-- The surface denominators pose no integrability problem on the diagonal.
No vanishing hypothesis near the equator is required for this step. -/
theorem integrableOn_fluxDiagonalTerm (m : ℕ) (hw : Continuous w) (hb : Continuous b)
    (heven : Function.Even b) (p q : Bool) :
    IntegrableOn (fluxDiagonalTerm w b p q) (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  have h : IntegrableOn (fun y => if p = q then (0 : ℝ) else fluxDensity w b y)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    by_cases hpq : p = q
    · simp only [ite_eq_left hpq]
      exact integrableOn_zero
    · simp only [ite_eq_right hpq]
      exact integrableOn_fluxDensity m hw hb
  exact h.congr_fun (fun _ hy => (fluxDiagonalTerm_eq w heven p q hy).symm)
    Metric.isOpen_ball.measurableSet

theorem fluxDensity_nonneg (hw : ∀ r, 0 ≤ w r) (b : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : 0 ≤ fluxDensity w b y :=
  mul_nonneg (hw _) (sq_nonneg _)

theorem fluxDiagonalTerm_nonneg (hw : ∀ r, 0 ≤ w r) (heven : Function.Even b) (p q : Bool)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ Metric.ball 0 1) :
    0 ≤ fluxDiagonalTerm w b p q y := by
  rw [fluxDiagonalTerm_eq w heven p q hy]
  split
  · exact le_rfl
  · exact fluxDensity_nonneg hw b y

/-- The radius `√2 / 2` is attained in every positive tangential dimension.
At that radius the height is the same and the cutoff is one. -/
theorem exists_fluxDensity_eq (hm : 1 ≤ m) (w : ℝ → ℝ)
    (hb_one : ∀ s : ℝ, 1 / 8 ≤ |s| → b s = 1) :
    ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, fluxDensity w b y = w (Real.sqrt 2) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨y, hy⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin m))
    (show 0 ≤ Real.sqrt 2 / 2 by positivity)
  refine ⟨y, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, hy]
    linarith [Real.sqrt_two_lt_three_halves]
  · have hheight : fluxHeight y = Real.sqrt 2 / 2 := by
      rw [fluxHeight, hy, show 1 - (Real.sqrt 2 / 2) ^ 2 = (Real.sqrt 2 / 2) ^ 2 by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)], Real.sqrt_sq (by positivity)]
    have hcut : 1 / 8 ≤ |Real.sqrt 2 / 2| := by
      rw [abs_of_nonneg (by positivity)]
      linarith [Real.one_lt_sqrt_two]
    rw [fluxDensity, hheight, hb_one _ hcut, show 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring,
      one_pow, mul_one]

/-- Positivity needs continuity and the stated values of the profiles. Evenness
is used in the reduction to a square, so it is unnecessary here. -/
theorem halfSpaceFlux_pos (hm : 1 ≤ m) (hw : Continuous w) (hw_nonneg : ∀ r, 0 ≤ w r)
    (hw_pos : 0 < w (Real.sqrt 2)) (hb : Continuous b)
    (hb_one : ∀ s : ℝ, 1 / 8 ≤ |s| → b s = 1) :
    0 < halfSpaceFlux m w b := by
  obtain ⟨y, hy, heq⟩ := exists_fluxDensity_eq hm w hb_one
  refine mul_pos (by positivity : 0 < 2 * (2 * Real.pi) ^ m) ?_
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_fluxDensity m hw hb)).2 ?_
  · exact ae_of_all _ (fluxDensity_nonneg hw_nonneg b)
  · exact ((continuous_fluxDensity hw hb).isOpen_support.inter Metric.isOpen_ball).measure_pos
      volume ⟨y, ne_of_gt (heq.symm ▸ hw_pos), hy⟩

/-- Strict positivity in the four-integral form produced by tangential inversion. -/
theorem fluxDiagonalSum_pos (hm : 1 ≤ m) (hw : Continuous w) (hw_nonneg : ∀ r, 0 ≤ w r)
    (hw_pos : 0 < w (Real.sqrt 2)) (hb : Continuous b) (heven : Function.Even b)
    (hb_one : ∀ s : ℝ, 1 / 8 ≤ |s| → b s = 1) :
    0 < (2 * Real.pi) ^ m *
      ∑ p : Bool, ∑ q : Bool, ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        fluxDiagonalTerm w b p q y := by
  rw [← halfSpaceFlux_eq_diagonal_sum m w heven]
  exact halfSpaceFlux_pos hm hw hw_nonneg hw_pos hb hb_one

end

end Gap
