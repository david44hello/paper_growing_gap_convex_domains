-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Definitions

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal Pointwise

namespace Gap

variable {d : ℕ} {k : ℝ}

-- The three conditions on a test field in the definition of variation.
private def PerimeterTest (F : Space d → Space d) : Prop :=
  ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ x, ‖F x‖ ≤ 1

-- Nonzero scaling ensures compact support of the pullback. The field values
-- are unchanged at corresponding points, so the same unit bound applies.
private theorem test_pullback (hk : k ≠ 0) {F : Space d → Space d} (hF : PerimeterTest F) :
    PerimeterTest (fun x => F (k • x)) :=
  ⟨hF.1.comp (contDiff_const_smul k), hF.2.1.comp_smul hk, fun x => hF.2.2 (k • x)⟩

private noncomputable def fieldDiv (F : Space d → Space d) (x : Space d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ F x (EuclideanSpace.single i 1) i

-- The chain rule contributes one factor of k to each diagonal entry.
private theorem fieldDiv_pullback (F : Space d → Space d) (k : ℝ) (x : Space d) :
    fieldDiv (fun y => F (k • y)) x = k * fieldDiv F (k • x) := by
  unfold fieldDiv
  rw [fderiv_comp_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

-- Haar change of variables gives k^d. The derivative in the pulled-back
-- divergence accounts for one power of k. Only the scale needs a sign
-- condition when passing to ofReal, since a test integral can be negative.
private theorem test_integral_dilate (hd : 2 ≤ d) (hk : 0 < k) (U : Set (Space d))
    (F : Space d → Space d) :
    ENNReal.ofReal (∫ y in dilate k U, fieldDiv F y) =
      ENNReal.ofReal (∫ x in U, fieldDiv (fun y => F (k • y)) x) *
        ENNReal.ofReal (k ^ (d - 1)) := by
  have hchange : (∫ x in U, fieldDiv F (k • x)) =
      (k ^ d)⁻¹ * ∫ y in dilate k U, fieldDiv F y := by
    simpa only [Space, finrank_euclideanSpace_fin, smul_eq_mul] using!
      Measure.setIntegral_comp_smul_of_pos volume (fieldDiv F) U hk
  simp_rw [fieldDiv_pullback]
  rw [← ENNReal.ofReal_mul' (pow_nonneg hk.le _), mul_comm _ (k ^ (d - 1)),
    integral_const_mul, hchange, ← mul_assoc (k ^ (d - 1)), ← pow_succ,
    Nat.sub_add_cancel (show 1 ≤ d by omega), mul_inv_cancel_left₀ (pow_ne_zero d hk.ne')]

/-- Dilation scales the extended perimeter, including when the supremum is infinite.
Every test on the dilated set pulls back to a test on the original set, and
precomposing with the inverse dilation supplies the converse. -/
theorem variation_dilate (hd : 2 ≤ d) (hk : 0 < k) (U : Set (Space d)) :
    variation (dilate k U) = variation U * ENNReal.ofReal (k ^ (d - 1)) := by
  unfold variation
  simp only [ENNReal.iSup_mul]
  apply le_antisymm
  · refine iSup₂_le fun F hF =>
      le_iSup₂_of_le (fun x => F (k • x)) (test_pullback hk.ne' hF) ?_
    exact (test_integral_dilate hd hk U F).le
  · refine iSup₂_le fun F hF =>
      le_iSup₂_of_le (fun y => F (k⁻¹ • y)) (test_pullback (inv_ne_zero hk.ne') hF) ?_
    have h := test_integral_dilate hd hk U (fun y => F (k⁻¹ • y))
    simp only [inv_smul_smul₀ hk.ne'] at h
    exact h.ge

/-- A positive dilation preserves and reflects finite perimeter. -/
theorem variation_dilate_lt_top_iff (hd : 2 ≤ d) (hk : 0 < k) (U : Set (Space d)) :
    variation (dilate k U) < ⊤ ↔ variation U < ⊤ := by
  rw [variation_dilate hd hk]
  constructor
  · intro h
    exact ENNReal.lt_top_of_mul_ne_top_left h.ne (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hk _))
  · intro h
    exact ENNReal.mul_lt_top h ENNReal.ofReal_lt_top

/-- The real-valued area in the unit-frequency reduction scales by k^(d-1). -/
theorem area_dilate (hd : 2 ≤ d) (hk : 0 < k) (U : Set (Space d)) :
    area (dilate k U) = area U * k ^ (d - 1) := by
  rw [area, area, variation_dilate hd hk, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hk.le _)]

end Gap
