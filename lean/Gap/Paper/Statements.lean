-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Proofs
public import Gap.CubeBounds

@[expose] public section
open scoped ENNReal

namespace Gap
namespace Paper

variable {d : ℕ}

/-- Theorem 1.1. In each dimension d ≥ 2 two positive constants work for all
bounded nonempty open convex sets of perimeter P and volume V. For k > 0
with k² at least the first Dirichlet eigenvalue, the Neumann count below
k² exceeds the Dirichlet count through k² by at least c P k^(d−1). At every
positive rank j the Neumann value at j plus the integer part of
c′ P (j/V)^(1−1/d) is strictly below the j-th Dirichlet eigenvalue. -/
theorem theorem_1_1 (hd : 2 ≤ d) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      (∀ k : ℝ, 0 < k → dir U 1 ≤ k^2 → GapBound U k (c * area U * k^(d-1))) ∧
      ∀ j : ℕ, 1 ≤ j → mu U (j + ⌊c' * area U *
        ((j : ℝ) / vol U) ^ (1 - 1 / (d : ℝ))⌋₊) < dir U j :=
  Gap.convex_theorem hd

/-- Theorem 1.2. In each dimension d ≥ 2, for each bounded nonempty open set
of finite perimeter P a positive constant depending on the set works for
every k > 0. The Neumann rank below k² exceeds the Dirichlet count through
k² by at least a P k^(d−1). The Neumann rank may be infinite. -/
theorem theorem_1_2 (hd : 2 ≤ d)
    (U : Set (Space d)) (hU : Domain U) (hP : variation U < ⊤) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℝ, 0 < k → GapBound U k (a * area U * k^(d-1)) :=
  Gap.fixed_theorem hd U hU hP

/-- Theorem 1.3. Fix a dimension d ≥ 2 and H > 0. Let U be a bounded nonempty
open set of volume V with k > 0. If U lies between parallel hyperplanes at
distance H/k, the Neumann rank below k² exceeds the Dirichlet count through
k² by at least c V k^d for a positive constant depending only on d and H.
The Neumann rank may be infinite. No perimeter assumption is needed. -/
theorem theorem_1_3 (hd : 2 ≤ d) {H : ℝ} (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → ∀ k : ℝ, 0 < k →
      Slab U (H/k) → GapBound U k (c * vol U * k^d) :=
  Gap.slab_theorem hd hH

/-- Section 1, Conjecture 2. One constant 0 < C ≤ 1/2 works for every bounded
nonempty open convex planar set of perimeter P and area V. For every integer
j ≥ 1 the Neumann value at j plus the integer part of C P √(j/(π V)) is
strictly below the j-th Dirichlet eigenvalue. -/
theorem corollary_planar :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1/2 ∧ ∀ U : Set (Space 2), Domain U → Convex ℝ U →
      ∀ j : ℕ, 1 ≤ j →
        mu U (j + ⌊C * area U * Real.sqrt ((j:ℝ)/(Real.pi * vol U))⌋₊) < dir U j :=
  Gap.planar_theorem

/-- Section 1, convex case of Conjecture 1. In each dimension d ≥ 2 one
constant 0 < C ≤ 1 works for every bounded nonempty open convex set.
For every integer j ≥ 1 the Neumann value at j plus the integer part of
C d ω_{d−1} j^(1−1/d) / (2 ω_d^(1−2/d)) is strictly below the j-th Dirichlet
eigenvalue. Here ωₘ denotes the volume of the m-dimensional unit ball. -/
theorem corollary_dimension (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      ∀ j : ℕ, 1 ≤ j →
        mu U (j + ⌊C * ((d:ℝ) * shiftOmega (d-1) /
          (2 * shiftOmega d ^ (1 - 2/(d:ℝ)))) * (j:ℝ) ^ (1 - 1/(d:ℝ))⌋₊) < dir U j :=
  Gap.dimension_theorem hd

/-- Section 6. On the open unit cube in dimension d ≥ 2 there is a constant C > 0.
At each frequency k ≥ 0 every Neumann index through k² is at most the closed
Dirichlet count plus C (1+k)^(d−1). At every j ≥ 1 a nonnegative integer shift p
with Neumann value at j+p at most the j-th Dirichlet value satisfies
p ≤ C j^(1−1/d). For every c > 0 and β > 1−1/d the shift ⌊c j^β⌋ gives the
strict reverse inequality at arbitrarily large positive ranks. -/
theorem cube_optimality (hd : 2 ≤ d) :
    let U := {x : Space d | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}
    ∃ C : ℝ, 0 < C ∧
      (∀ k : ℝ, 0 ≤ k → ∀ j : ℕ, 1 ≤ j → mu U j ≤ k^2 →
        (j:ℝ) ≤ closedCount U (k^2) + C * (1+k)^(d-1)) ∧
      (∀ j p : ℕ, 1 ≤ j → mu U (j+p) ≤ dir U j →
        (p:ℝ) ≤ C * (j:ℝ) ^ (1 - 1/(d:ℝ))) ∧
      ∀ c β : ℝ, 0 < c → 1 - 1 / (d : ℝ) < β → ∀ J : ℕ,
        ∃ j : ℕ, J ≤ j ∧ 1 ≤ j ∧ dir U j < mu U (j + ⌊c * (j : ℝ) ^ β⌋₊) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨2 * (d:ℝ) * (2 * (d:ℝ) + 2) ^ (d-1), by positivity,
    fun _ hk _ hj h => Gap.cube_closed_bound hd hk hj h,
    fun _ _ hj h => Gap.cube_shift_bound hd hj h,
    fun _ _ hc hβ J => Gap.cube_power_optimal hd hc hβ J⟩

end Paper
end Gap
