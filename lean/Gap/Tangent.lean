-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators
namespace Gap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem support_patch {n m z : E} {δ : ℝ} (hn : 0 ≤ ⟪n,z⟫)
    (hm : ⟪m,z⟫ ≤ 0) (hd : ‖n - m‖ ≤ δ / 4) :
    |⟪n,z⟫| ≤ δ / 4 * ‖z‖ ∧ |⟪m,z⟫| ≤ δ / 4 * ‖z‖ := by
  have hdiff : ⟪n,z⟫ - ⟪m,z⟫ ≤ δ / 4 * ‖z‖ := by
    calc
      ⟪n,z⟫ - ⟪m,z⟫ = ⟪n - m,z⟫ := by rw [inner_sub_left]
      _ ≤ |⟪n - m,z⟫| := le_abs_self _
      _ ≤ ‖n - m‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ δ / 4 * ‖z‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg z)
  constructor
  · rw [abs_of_nonneg hn]
    linarith
  · rw [abs_of_nonpos hm]
    linarith

theorem nonstationary {p n v : E} {δ : ℝ} (hn : ‖n‖ = 1)
    (hp : δ ≤ |⟪n,p⟫|) (hv : |⟪n,v⟫| ≤ δ / 4) :
    3 * δ / 4 ≤ ‖p - v‖ ∧ 3 * δ / 4 ≤ ‖p + v‖ := by
  have hminus : |⟪n,p⟫| ≤ ‖p - v‖ + δ / 4 := by
    calc
      |⟪n,p⟫| = |⟪n,p - v⟫ + ⟪n,v⟫| := by
        simp only [inner_sub_right, sub_add_cancel]
      _ ≤ |⟪n,p - v⟫| + |⟪n,v⟫| := by
        simpa only [Real.norm_eq_abs] using
          (norm_add_le (⟪n,p - v⟫ : ℝ) ⟪n,v⟫)
      _ ≤ ‖p - v‖ + δ / 4 := by
        apply add_le_add _ hv
        simpa only [hn, one_mul] using
          (abs_real_inner_le_norm n (p - v))
  have hplus : |⟪n,p⟫| ≤ ‖p + v‖ + δ / 4 := by
    calc
      |⟪n,p⟫| = |⟪n,p + v⟫ - ⟪n,v⟫| := by
        simp only [inner_add_right, add_sub_cancel_right]
      _ ≤ |⟪n,p + v⟫| + |⟪n,v⟫| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sub_le (⟪n,p + v⟫ : ℝ) ⟪n,v⟫)
      _ ≤ ‖p + v‖ + δ / 4 := by
        apply add_le_add _ hv
        simpa only [hn, one_mul] using
          (abs_real_inner_le_norm n (p + v))
  constructor <;> linarith

end Gap
