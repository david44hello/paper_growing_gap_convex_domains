-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import HeatDomain.Core

@[expose] public section
namespace Gap
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

open Metric in
theorem shiftOmega_pos (m : ℕ) : 0 < shiftOmega m := by
  unfold shiftOmega
  exact ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin m)) zero_lt_one).ne'
    measure_ball_lt_top.ne

/-- The ratio of the isoperimetric coefficient to the proposed shift
coefficient, capped at one. -/
noncomputable def dimensionShiftConstant (d : ℕ) (c' : ℝ) : ℝ :=
  min 1
    (c' * ((d : ℝ) * shiftOmega d ^ (1 / (d : ℝ))) /
      ((d : ℝ) * shiftOmega (d - 1) /
        (2 * shiftOmega d ^ (1 - 2 / (d : ℝ)))))

noncomputable def planarShiftConstant (c' : ℝ) : ℝ :=
  min (1 / 2 : ℝ) (Real.pi ^ (1 / 2 : ℝ) * c')

/-- Decreasing the real shift preserves the strict spectral comparison. -/
theorem strict_shift_mono {μ : ℕ → ℝ} {j : ℕ} {s t E : ℝ}
    (hμ : Monotone μ) (hst : s ≤ t)
    (h : μ (j + ⌊t⌋₊) < E) :
    μ (j + ⌊s⌋₊) < E :=
  lt_of_le_of_lt
    (hμ (Nat.add_le_add (le_refl j) (Nat.floor_mono hst))) h

theorem shift_rpow_cancel {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (r : ℝ) :
    a ^ r * (x / a) ^ r = x ^ r := by
  rw [Real.div_rpow hx ha.le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos ha r).ne']

/-- The dimension-only shift of §1, with a constant uniform in the
volume, perimeter, rank and spectral sequences. -/
theorem dimension_shift {d : ℕ} (hd : 2 ≤ d) {c' : ℝ} (hc' : 0 < c') :
    0 < dimensionShiftConstant d c' ∧
    dimensionShiftConstant d c' ≤ 1 ∧
    ∀ (j : ℕ) (μ f : ℕ → ℝ) (P V : ℝ),
      1 ≤ j → Monotone μ → 0 < V →
      (d : ℝ) * shiftOmega d ^ (1 / (d : ℝ)) *
        V ^ (1 - 1 / (d : ℝ)) ≤ P →
      μ (j + ⌊c' * P * ((j : ℝ) / V) ^ (1 - 1 / (d : ℝ))⌋₊) < f j →
      μ (j + ⌊dimensionShiftConstant d c' *
        ((d : ℝ) * shiftOmega (d - 1) /
          (2 * shiftOmega d ^ (1 - 2 / (d : ℝ)))) *
        (j : ℝ) ^ (1 - 1 / (d : ℝ))⌋₊) < f j := by
  let α : ℝ := 1 - 1 / (d : ℝ)
  let A : ℝ := (d : ℝ) * shiftOmega d ^ (1 / (d : ℝ))
  let B : ℝ := (d : ℝ) * shiftOmega (d - 1) /
    (2 * shiftOmega d ^ (1 - 2 / (d : ℝ)))
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : 0 < A :=
    mul_pos hd' (Real.rpow_pos_of_pos (shiftOmega_pos d) _)
  have hB : 0 < B :=
    div_pos (mul_pos hd' (shiftOmega_pos (d - 1)))
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (shiftOmega_pos d) _))
  have hCpos : 0 < dimensionShiftConstant d c' := by
    change 0 < min 1 (c' * A / B)
    exact lt_min zero_lt_one (div_pos (mul_pos hc' hA) hB)
  have hCone : dimensionShiftConstant d c' ≤ 1 := by
    change min 1 (c' * A / B) ≤ 1
    exact min_le_left _ _
  have hcoeff : dimensionShiftConstant d c' * B ≤ c' * A := by
    apply (le_div_iff₀ hB).mp
    change min 1 (c' * A / B) ≤ c' * A / B
    exact min_le_right _ _
  refine ⟨hCpos, hCone, ?_⟩
  intro j μ f P V hj hμ hV hiso hshift
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hJ : 0 ≤ (j : ℝ) ^ α :=
    Real.rpow_nonneg hj'.le _
  have hJV : 0 ≤ ((j : ℝ) / V) ^ α :=
    Real.rpow_nonneg (div_nonneg hj'.le hV.le) _
  have hcancel : V ^ α * ((j : ℝ) / V) ^ α = (j : ℝ) ^ α :=
    shift_rpow_cancel hj'.le hV α
  change A * V ^ α ≤ P at hiso
  refine strict_shift_mono hμ ?_ hshift
  change dimensionShiftConstant d c' * B * (j : ℝ) ^ α ≤
    c' * P * ((j : ℝ) / V) ^ α
  calc
    dimensionShiftConstant d c' * B * (j : ℝ) ^ α
        ≤ c' * A * (j : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right hcoeff hJ
    _ = c' * (A * V ^ α) * ((j : ℝ) / V) ^ α := by
      rw [← hcancel]
      ac_rfl
    _ ≤ c' * P * ((j : ℝ) / V) ^ α :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hiso hc'.le) hJV

/-- The planar shift of §1 with C = min(1/2, √π c'). -/
theorem planar_shift {c' : ℝ} (hc' : 0 < c') :
    0 < planarShiftConstant c' ∧
    planarShiftConstant c' ≤ (1 / 2 : ℝ) ∧
    ∀ (j : ℕ) (μ f : ℕ → ℝ) (P V : ℝ),
      1 ≤ j → Monotone μ → 0 ≤ P → 0 < V →
      μ (j + ⌊c' * P * ((j : ℝ) / V) ^ (1 - 1 / (2 : ℝ))⌋₊) < f j →
      μ (j + ⌊planarShiftConstant c' * P *
        ((j : ℝ) / (Real.pi * V)) ^ (1 / 2 : ℝ)⌋₊) < f j := by
  let r : ℝ := 1 / 2
  have hπ : 0 < Real.pi ^ r := Real.rpow_pos_of_pos Real.pi_pos r
  have hCpos : 0 < planarShiftConstant c' := by
    change 0 < min (1 / 2 : ℝ) (Real.pi ^ r * c')
    exact lt_min (by norm_num) (mul_pos hπ hc')
  have hChalf : planarShiftConstant c' ≤ (1 / 2 : ℝ) := by
    unfold planarShiftConstant
    exact min_le_left _ _
  have hC : planarShiftConstant c' ≤ Real.pi ^ r * c' := by
    change min (1 / 2 : ℝ) (Real.pi ^ r * c') ≤ Real.pi ^ r * c'
    exact min_le_right _ _
  refine ⟨hCpos, hChalf, ?_⟩
  intro j μ f P V hj hμ hP hV hshift
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hpow : 0 ≤ ((j : ℝ) / (Real.pi * V)) ^ r :=
    Real.rpow_nonneg
      (div_nonneg hj'.le (mul_pos Real.pi_pos hV).le) _
  have hscale :
      Real.pi ^ r * ((j : ℝ) / (Real.pi * V)) ^ r =
        ((j : ℝ) / V) ^ r := by
    rw [mul_comm Real.pi V, ← div_div]
    exact shift_rpow_cancel (div_nonneg hj'.le hV.le) Real.pi_pos r
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hshift
  refine strict_shift_mono hμ ?_ hshift
  change planarShiftConstant c' * P * ((j : ℝ) / (Real.pi * V)) ^ r ≤
    c' * P * ((j : ℝ) / V) ^ r
  calc
    planarShiftConstant c' * P * ((j : ℝ) / (Real.pi * V)) ^ r
        ≤ (Real.pi ^ r * c') * P * ((j : ℝ) / (Real.pi * V)) ^ r :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC hP) hpow
    _ = c' * P *
        (Real.pi ^ r * ((j : ℝ) / (Real.pi * V)) ^ r) := by
      ac_rfl
    _ = c' * P * ((j : ℝ) / V) ^ r := by rw [hscale]

end Gap
