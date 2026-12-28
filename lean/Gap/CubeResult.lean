-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.CubeIndex
public import Gap.CubeDir
public import Gap.CubeNeu

@[expose] public noncomputable section
open Filter SpectralBarron
namespace Gap

/-- Quantitative Dirichlet–Neumann spectral gap on the open unit cube `(0, 1)^d`.

At lattice cutoff radius `R`, combining the Dirichlet sine-mode construction with the
Neumann cosine-mode trial-space bound yields `dir (unitOpenCube d) j < mu (unitOpenCube d) (j + s)`
for `j = (cubePos d R).card ≥ 1` whenever the index shift `s` exceeds the boundary-face
lattice excess bound `d * (R + 1) ^ (d - 1)`. -/
theorem cube_gap {d R s : ℕ} (hd : 2 ≤ d)
    (hj : 1 ≤ (cubePos d R).card) (hs : d * (R + 1) ^ (d - 1) < s) :
    dir (unitOpenCube d) (cubePos d R).card <
      mu (unitOpenCube d) ((cubePos d R).card + s) := by
  refine cube_index_gap hd (cube_dir_modes hd) ?_ hj hs
  intro _ _ h he
  exact cube_neu_bound hd h he

/-- Sharpness of the `1 - 1 / d` exponent for the Dirichlet–Neumann eigenvalue index shift
on the open unit cube `(0, 1)^d` (`d ≥ 2`).

For any constant `c > 0`, exponent `β > 1 - 1 / d`, and threshold `J`, choosing a sufficiently
large integer `n ≥ max J 1` and taking `j = (cubePos d (d * n)).card` (the count of positive
lattice points in the ball of radius `d * n`) gives `j ≥ n ^ d ≥ n ≥ max J 1`, while the
asymptotic shift `⌊c * j ^ β⌋₊` strictly exceeds the boundary lattice excess
`d * (d * n + 1) ^ (d - 1)`. Applying `cube_gap` then yields
`dir (unitOpenCube d) j < mu (unitOpenCube d) (j + ⌊c * j ^ β⌋₊)`. -/
theorem cube_power_optimal {d : ℕ} (hd : 2 ≤ d) {c β : ℝ} (hc : 0 < c)
    (hβ : 1 - 1 / (d : ℝ) < β) (J : ℕ) :
    ∃ j : ℕ, J ≤ j ∧ 1 ≤ j ∧ dir (unitOpenCube d) j <
      mu (unitOpenCube d) (j + ⌊c * (j : ℝ) ^ β⌋₊) := by
  have ⟨N, hN⟩ := eventually_atTop.mp (cube_floor_gt_excess hd hc hβ)
  let n : ℕ := max N (max J 1)
  have hnN : N ≤ n := le_max_left _ _
  have hnJ : J ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hd0 : d ≠ 0 := by omega
  have hnd : n ≤ n ^ d := le_self_pow₀ hn1 hd0
  have hcard : n ^ d ≤ (cubePos d (d * n)).card := cubePos_card_lower d n
  have hJ : J ≤ (cubePos d (d * n)).card := le_trans hnJ (le_trans hnd hcard)
  have h1 : 1 ≤ (cubePos d (d * n)).card := le_trans hn1 (le_trans hnd hcard)
  have hs : d * (d * n + 1) ^ (d - 1) <
      ⌊c * ((cubePos d (d * n)).card : ℝ) ^ β⌋₊ :=
    hN n hnN (cubePos d (d * n)).card hcard
  exact ⟨(cubePos d (d * n)).card, hJ, h1, cube_gap hd h1 hs⟩

end Gap
