-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The squared spherical gradients at two separated unit normals
have sum at least `1 / 2`. -/
theorem double_spherical_gradient_lower_bound
    {p q v : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hv : ‖v‖ = 1)
    (hmin : 1 ≤ ‖p - q‖) (hmax : ‖p - q‖ ≤ Real.sqrt 3) :
    (1 : ℝ) / 2 ≤
      ‖v - ⟪v, p⟫ • p‖ ^ 2 + ‖v - ⟪v, q⟫ • q‖ ^ 2 := by
  have hlo : 1 ≤ ‖p - q‖ ^ 2 := by
    simpa only [one_pow] using
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hmin 2)
  have hhi : ‖p - q‖ ^ 2 ≤ 3 := by
    simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using
      (pow_le_pow_left₀ (norm_nonneg (p - q)) hmax 2)
  have hr := sq_nonneg
    ‖(3 : ℝ) • v - (2 * ⟪v, p⟫) • p - (2 * ⟪v, q⟫) • q‖
  have hs := mul_nonneg (sub_nonneg.mpr hlo)
    (sq_nonneg (⟪v, p⟫ + ⟪v, q⟫))
  have hd := mul_nonneg (sub_nonneg.mpr hhi)
    (sq_nonneg (⟪v, p⟫ - ⟪v, q⟫))
  -- The three nonnegative terms sum to six times the excess over 1 / 2.
  simp only [norm_sub_sq_real, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hp, hq, hv] at hr hs hd ⊢
  linarith only [hr, hs, hd]

/-- The sharp single-normal bound away from both poles. -/
theorem spherical_gradient_truncation_sharp
    {p v : E} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hminus : ε ≤ ‖p - v‖) (hplus : ε ≤ ‖p + v‖) :
    ε ^ 2 - ε ^ 4 / 4 ≤ ‖v - ⟪v, p⟫ • p‖ ^ 2 := by
  rw [norm_sub_rev p v] at hminus
  rw [add_comm p v] at hplus
  have hm := sub_nonneg.mpr (pow_le_pow_left₀ hε hminus 2)
  have hp' := sub_nonneg.mpr (pow_le_pow_left₀ hε hplus 2)
  have hprod := mul_nonneg hm hp'
  simp only [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp, hv] at hprod ⊢
  linarith only [hprod]

/-- A uniform quadratic lower bound for the truncated spherical gradient. -/
theorem spherical_gradient_truncation_lower_bound
    {p v : E} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hminus : ε ≤ ‖p - v‖) (hplus : ε ≤ ‖p + v‖) :
    ε ^ 2 / 2 ≤ ‖v - ⟪v, p⟫ • p‖ ^ 2 := by
  have hm := pow_le_pow_left₀ hε hminus 2
  have hp' := pow_le_pow_left₀ hε hplus 2
  rw [norm_sub_sq_real, hp, hv] at hm
  rw [norm_add_sq_real, hp, hv] at hp'
  have hε₂ : 0 ≤ 2 - ε ^ 2 := by
    linarith only [hm, hp']
  have hsharp := spherical_gradient_truncation_sharp hp hv hε hminus hplus
  linarith only [hsharp, mul_nonneg (sq_nonneg ε) hε₂]

end Gap
