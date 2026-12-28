-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.CubeEndpoints
public import Gap.CubeRadius
public import Gap.CubeShell

@[expose] public noncomputable section
open SpectralBarron

namespace Gap
variable {d j p : ℕ}

/-- The upper estimate holds at every positive rank, including the last
rank of any Dirichlet eigenvalue. Bracket j by two consecutive radii. -/
theorem cube_shift_bound (hd : 2 ≤ d) (hj : 1 ≤ j)
    (h : mu (unitOpenCube d) (j+p) ≤ dir (unitOpenCube d) j) :
    (p:ℝ) ≤ 2 * (d:ℝ) * (2 * (d:ℝ) + 2) ^ (d-1) * (j:ℝ) ^ (1-1/(d:ℝ)) := by
  obtain ⟨r,hl,hu⟩ := cube_bracket hd hj
  have hn := cube_cosine_upper hd (by omega : 1 ≤ j+p) (h.trans (cube_sine_upper hd hj hu))
  have hs := cube_shell hd r
  have hp : p ≤ 2 * d * (r+2) ^ (d-1) := by omega
  exact (Nat.cast_le.mpr hp).trans (cube_scale hd hj hl)

/-- Closed endpoints on both sides. The bound applies to every Neumann
index through the cutoff, hence to the entire closed count. -/
theorem cube_closed_bound (hd : 2 ≤ d) {k : ℝ} (hk : 0 ≤ k) (hj : 1 ≤ j)
    (h : mu (unitOpenCube d) j ≤ k^2) :
    (j:ℝ) ≤ closedCount (unitOpenCube d) (k^2) +
      2 * (d:ℝ) * (2 * (d:ℝ) + 2) ^ (d-1) * (1+k) ^ (d-1) := by
  obtain ⟨r,hr,hl,hu⟩ := cube_frequency_bracket hd hk hj h
  have hsum := hu.trans (cube_shell hd r)
  have hbase : (r:ℝ) + 2 ≤ (2 * (d:ℝ) + 2) * (1+k) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hk, Nat.cast_nonneg (α := ℝ) d]
  have hpow := pow_le_pow_left₀ (by positivity) hbase (d-1)
  rw [mul_pow] at hpow
  have hreal : (j:ℝ) ≤ ((cubePos d r).card:ℝ) +
      2 * (d:ℝ) * ((r:ℝ)+2)^(d-1) := by exact_mod_cast hsum
  refine hreal.trans (add_le_add (Nat.cast_le.mpr hl) ?_)
  rw [mul_assoc (2 * (d:ℝ))]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

end Gap
