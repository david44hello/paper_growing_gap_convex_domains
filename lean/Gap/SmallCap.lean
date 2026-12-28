-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem abs_inner_lt_one_of_ne_of_ne_neg {p q : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hne : p ≠ q) (hne_neg : p ≠ -q) :
    |⟪p, q⟫| < 1 := by
  have hsub : 0 < ‖p - q‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hadd : 0 < ‖p + q‖ ^ 2 := by
    rw [← sub_neg_eq_add]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_neg)) 2
  rw [norm_sub_sq_real, hp, hq] at hsub
  rw [norm_add_sq_real, hp, hq] at hadd
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem sphere_diff_exists_right_inverse {p q : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : |⟪p, q⟫| < 1) :
    ∃ L : E →L[ℝ] E × E, ∀ h : E,
      ⟪p, (L h).1⟫ = 0 ∧
      ⟪q, (L h).2⟫ = 0 ∧
      (L h).2 - (L h).1 = h := by
  let d : ℝ := 1 - ⟪p, q⟫ ^ 2
  let u : E := q - ⟪p, q⟫ • p
  have hd : d ≠ 0 := by
    apply ne_of_gt
    dsimp only [d]
    obtain ⟨hl, hr⟩ := abs_lt.mp hpq
    nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)]
  have hpu : ⟪p, u⟫ = 0 := by
    dsimp only [u]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  have hqu : ⟪q, u⟫ = d := by
    have hcomm : ⟪q, p⟫ = ⟪p, q⟫ := real_inner_comm _ _
    dsimp only [u, d]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hq,
      hcomm]
    ring
  let A : E →L[ℝ] E := ((-d⁻¹) • innerSL ℝ q).smulRight u
  have hA (h : E) : A h = -(⟪q, h⟫ / d) • u := by
    change ((-d⁻¹) * ⟪q, h⟫) • u = _
    rw [neg_mul, mul_comm, div_eq_mul_inv]
  refine ⟨A.prod (ContinuousLinearMap.id ℝ E + A), ?_⟩
  intro h
  change ⟪p, A h⟫ = 0 ∧ ⟪q, h + A h⟫ = 0 ∧ h + A h - A h = h
  rw [hA h]
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_smul_right, hpu, mul_zero]
  · rw [inner_add_right, real_inner_smul_right, hqu, neg_mul,
      div_mul_cancel₀ _ hd, add_neg_cancel]
  · simp

end Gap
