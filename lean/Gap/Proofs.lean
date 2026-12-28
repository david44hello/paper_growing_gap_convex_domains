-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.TrialSpectrum
public import Gap.Reduced
public import Gap.Phase
public import Gap.DoubleVector
public import Gap.DoubleSine
public import Gap.BVGeometry

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ}

/-- Theorem 1.1. Both positive constants work simultaneously for all
bounded nonempty open convex sets. The count uses the strict Neumann
endpoint and the closed Dirichlet endpoint. -/
theorem convex_theorem (hd : 2 ≤ d) :
    ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      (∀ k : ℝ, 0 < k → dir U 1 ≤ k^2 → GapBound U k (c * area U * k^(d-1))) ∧
      ∀ j : ℕ, 1 ≤ j → mu U (j + ⌊c' * area U *
        ((j : ℝ) / vol U) ^ (1 - 1 / (d : ℝ))⌋₊) < dir U j :=
  convex_gap hd (forms_exist hd) (bvAlpha_pos d) (bv_convex_surface hd) (Orbit.single_phase d)
    (doublePhase_of_bound hd (Orbit.double_bound d)) (doubleCos_of_bound hd (Orbit.double_bound d))

/-- Theorem 1.2. Each bounded nonempty open set of finite perimeter admits
a positive constant working at every positive frequency. -/
theorem fixed_theorem (hd : 2 ≤ d)
    (U : Set (Space d)) (hU : Domain U) (hP : variation U < ⊤) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℝ, 0 < k → GapBound U k (a * area U * k^(d-1)) := by
  exact fixed_gap hd (forms_exist hd) (bvAlpha_pos d)
    (fun _ hv hp => bv_fixed_surface hd hv hp) (Orbit.single_phase d)
    (doublePhase_of_bound hd (Orbit.double_bound d)) (doubleCos_of_bound hd (Orbit.double_bound d))
    U hU hP

/-- Section 1, Conjecture 2. A single positive constant at most one half
works for all bounded nonempty open convex planar sets. -/
theorem planar_theorem :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1/2 ∧ ∀ U : Set (Space 2), Domain U → Convex ℝ U →
      ∀ j : ℕ, 1 ≤ j →
        mu U (j + ⌊C * area U * Real.sqrt ((j:ℝ)/(Real.pi * vol U))⌋₊) < dir U j :=
  planar_gap (forms_exist le_rfl) (bvAlpha_pos 2) (bv_convex_surface le_rfl) (Orbit.single_phase 2)
    (doublePhase_of_bound le_rfl (Orbit.double_bound 2)) (doubleCos_of_bound le_rfl (Orbit.double_bound 2))

/-- Section 1, convex case of Conjecture 1. The normalized power shift
works at all positive ranks with a positive coefficient at most one. -/
theorem dimension_theorem (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      ∀ j : ℕ, 1 ≤ j →
        mu U (j + ⌊C * ((d:ℝ) * shiftOmega (d-1) /
          (2 * shiftOmega d ^ (1 - 2/(d:ℝ)))) * (j:ℝ) ^ (1 - 1/(d:ℝ))⌋₊) < dir U j :=
  convex_shift hd (forms_exist hd) (bvAlpha_pos d) (bv_convex_surface hd) (Orbit.single_phase d)
    (doublePhase_of_bound hd (Orbit.double_bound d)) (doubleCos_of_bound hd (Orbit.double_bound d))
    bv_isoperimetric

end Gap
