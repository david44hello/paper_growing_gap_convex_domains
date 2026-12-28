-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.CubeResult

@[expose] public noncomputable section
open SpectralBarron
namespace Gap

variable {d r j : ℕ}

/-- Each rank through the positive lattice count has Dirichlet value
at most the corresponding cutoff. -/
theorem cube_sine_upper (hd : 2 ≤ d) (hj : 1 ≤ j) (hr : j ≤ (cubePos d r).card) :
    dir (unitOpenCube d) j ≤ Real.pi^2 * (r:ℝ)^2 := by
  obtain ⟨e,he,hD⟩ := cube_dir_modes hd
  have hupper := (hD ((cubePos d r).card-1)).trans (ordered_mode_le e he (hj.trans hr))
  rw [Nat.sub_add_cancel (hj.trans hr)] at hupper
  exact (dir_mono hd (cube_domain d) hr).trans hupper

/-- The integer gap between successive squared mode lengths makes
the cosine upper bound valid with the closed spectral endpoint. -/
theorem cube_cosine_upper (hd : 2 ≤ d) (hj : 1 ≤ j)
    (h : mu (unitOpenCube d) j ≤ Real.pi^2 * (r:ℝ)^2) :
    j ≤ (cubeNonneg d r).card := by
  by_contra! hlt
  apply (show Real.pi^2 * (r:ℝ)^2 < Real.pi^2 * ((r:ℝ)^2+1) from
    mul_lt_mul_of_pos_left (by linarith) (by positivity)).not_ge
  refine le_trans (le_csInf (trial_set_nonempty hd (cube_domain d) hj) ?_) h
  rintro q ⟨_,m,hm,ht⟩
  by_contra! hq
  exact hlt.not_ge (hm.trans (cube_neu_bound hd ht hq))

/-- A lower bound for the closed Dirichlet count from integer radii. -/
theorem cube_count_lower (hd : 2 ≤ d) {k : ℝ} (h : Real.pi * (r:ℝ) ≤ k) :
    (cubePos d r).card ≤ closedCount (unitOpenCube d) (k^2) := by
  by_cases hzero : (cubePos d r).card = 0
  · rw [hzero]
    exact Nat.zero_le _
  have hh := cube_sine_upper hd (show 1 ≤ (cubePos d r).card by omega) le_rfl
  rw [← mul_pow] at hh
  exact (count_through hd (cube_domain d)).trans
    (count_mono hd (cube_domain d) (hh.trans (pow_le_pow_left₀ (by positivity) h 2)))

/-- The two estimates use consecutive integer radii. The offset one
allows every nonnegative frequency, including frequencies below π. -/
theorem cube_frequency_bracket (hd : 2 ≤ d) {k : ℝ} (hk : 0 ≤ k) (hj : 1 ≤ j)
    (h : mu (unitOpenCube d) j ≤ k^2) :
    ∃ r : ℕ, (r:ℝ) ≤ k ∧ (cubePos d r).card ≤ closedCount (unitOpenCube d) (k^2) ∧
      j ≤ (cubeNonneg d (r+1)).card := by
  let r := ⌊k / Real.pi⌋₊
  have hlo : Real.pi * r ≤ k :=
    (le_div_iff₀' Real.pi_pos).mp (Nat.floor_le (div_nonneg hk Real.pi_pos.le))
  have hhi : k < Real.pi * ((r:ℝ)+1) :=
    (div_lt_iff₀' Real.pi_pos).mp (Nat.lt_floor_add_one _)
  refine ⟨r,?_,cube_count_lower hd hlo,cube_cosine_upper hd hj (h.trans ?_)⟩
  · exact (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])).trans hlo
  · rw [← mul_pow, Nat.cast_add, Nat.cast_one]
    exact pow_le_pow_left₀ hk hhi.le _

end Gap
