-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators

namespace Gap

theorem heat_to_count {d : ℕ} {k V tr N : ℝ} (hk : 0 < k)
    (hcount : N ≤ Real.exp (k^2 * (1/k^2)) * tr)
    (htrace : tr ≤ (4 * Real.pi * (1/k^2)) ^ (-(d : ℝ) / 2) * V) :
    N ≤ (Real.exp 1 * (4 * Real.pi) ^ (-(d : ℝ) / 2)) * V * k^d := by
  have htime : k ^ 2 * (1 / k ^ 2) = (1 : ℝ) := by
    field_simp [ne_of_gt hk]
  have hbase : (1 / k ^ 2 : ℝ) = k ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hk.le]
    norm_num [Real.rpow_natCast, one_div]
  have hpower : (1 / k ^ 2 : ℝ) ^ (-(d : ℝ) / 2) = k ^ d := by
    rw [hbase, ← Real.rpow_mul hk.le]
    have hexponent : (-2 : ℝ) * (-(d : ℝ) / 2) = (d : ℝ) := by
      ring
    rw [hexponent, Real.rpow_natCast]
  calc
    N ≤ Real.exp 1 * tr := by
      simpa only [htime] using hcount
    _ ≤ Real.exp 1 *
        ((4 * Real.pi * (1 / k ^ 2)) ^ (-(d : ℝ) / 2) * V) :=
      mul_le_mul_of_nonneg_left htrace (le_of_lt (Real.exp_pos 1))
    _ = (Real.exp 1 * (4 * Real.pi) ^ (-(d : ℝ) / 2)) * V * k ^ d := by
      rw [Real.mul_rpow
        (show (0 : ℝ) ≤ 4 * Real.pi by positivity)
        (show (0 : ℝ) ≤ 1 / k ^ 2 by positivity), hpower]
      ring

end Gap
