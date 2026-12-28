-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal

noncomputable section

namespace HeatDomain

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

/-- Squared L² mass, integrated in ambient Lebesgue measure. -/
def mass (u : Space d → ℝ) : ℝ := ∫ x, (u x) ^ 2

/-- Sum of the squares of the Euclidean partial derivatives, integrated on the whole space. -/
def energy (u : Space d → ℝ) : ℝ :=
  ∫ x, ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2

/-- Real smooth functions with compact support contained in the open set. -/
def testFunctions (U : Set (Space d)) : Submodule ℝ (Space d → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' := fun ⟨ha, hb, hc⟩ ⟨hd, he, hf⟩ =>
    ⟨ha.add hd, hb.add he, (tsupport_add _ _).trans (union_subset hc hf)⟩
  smul_mem' := fun c _ ⟨ha,hb,hc⟩ => ⟨contDiff_const.smul ha, hb.smul_left,
    (tsupport_smul_subset_right (fun _ => c) _).trans hc⟩

def dirichletUpperBounds (U : Set (Space d)) (k : ℕ) : Set ℝ :=
  {m : ℝ | ∃ V : Submodule ℝ (Space d → ℝ),
    V ≤ testFunctions U ∧ Module.finrank ℝ V = k + 1 ∧ ∀ u ∈ V, energy u ≤ m * mass u}

/-- The (k + 1)-st variational eigenvalue. Only used for nonempty open U. -/
def eigenvalue (U : Set (Space d)) (k : ℕ) := sInf (dirichletUpperBounds U k)

open Classical in
def count (U : Set (Space d)) (E : ℝ) : ℕ :=
  if U = ∅ then 0 else Set.ncard {k | eigenvalue U k ≤ E}

end HeatDomain

namespace Gap

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {U : Set (Space d)}

structure Domain (U : Set (Space d)) : Prop where
  isOpen : IsOpen U
  bounded : Bornology.IsBounded U
  nonempty : U.Nonempty

abbrev vol (U : Set (Space d)) : ℝ := volume.real U

/-- Distributional perimeter by duality against compactly supported smooth vector fields. -/
def variation (U : Set (Space d)) : ℝ≥0∞ :=
  ⨆ F : Space d → Space d, ⨆ (_ : ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ x, ‖F x‖ ≤ 1), ENNReal.ofReal (∫ x in U,
        ∑ i : Fin d, fderiv ℝ F x (EuclideanSpace.single i 1) i)

def area (U : Set (Space d)) : ℝ := (variation U).toReal

def Slab (U : Set (Space d)) (w : ℝ) : Prop :=
  ∃ v : Space d, ‖v‖ = 1 ∧ ∃ a : ℝ, ∀ x ∈ U, a ≤ ⟪v,x⟫ ∧ ⟪v,x⟫ ≤ a + w

/-- The real function and its weak gradient are square-integrable on `U`. No boundary condition is imposed. -/
def Admissible (U : Set (Space d)) (f : Space d → ℝ) (g : Fin d → Space d → ℝ) : Prop :=
  MemLp f 2 (volume.restrict U) ∧ ∀ i, MemLp (g i) 2 (volume.restrict U) ∧
    ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in U, g i x * φ x)

/-- A real trial space of dimension m with Rayleigh quotient at most e.
The positive mass requirement expresses independence modulo null sets. -/
def Trial (U : Set (Space d)) (m : ℕ) (e : ℝ) : Prop :=
  ∃ (u : Fin m → Space d → ℝ) (g : Fin m → Fin d → Space d → ℝ),
    (∀ j, Admissible U (u j) (g j)) ∧
    ∀ a : Fin m → ℝ, a ≠ 0 →
      let mass := ∫ x in U, (∑ j, a j * u j x)^2
      0 < mass ∧ (∫ x in U, ∑ i, (∑ j, a j * g j i x)^2) ≤ e * mass

/-- One-based Neumann variational value. Only used for j positive. -/
def mu (U : Set (Space d)) (j : ℕ) : ℝ :=
  sInf {e : ℝ | 0 ≤ e ∧ ∃ m ≥ j, Trial U m e}

/-- Finite upper bounds on the rank of the open spectral interval [0,E).
When the rank is infinite, no natural number satisfies this predicate. -/
def Upper (U : Set (Space d)) (E : ℝ) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (e : ℝ), 0 ≤ e → e < E → Trial U m e → m ≤ n

/-- The j-th Dirichlet eigenvalue with multiplicities, indexed from one. -/
def dir (U : Set (Space d)) (j : ℕ) : ℝ := HeatDomain.eigenvalue U (j-1)

abbrev closedCount (U : Set (Space d)) (E : ℝ) := HeatDomain.count U E

/-- This formulation of the gap bound avoids subtracting two truncated cardinals. -/
def GapBound (U : Set (Space d)) (k t : ℝ) : Prop :=
  ∀ n : ℕ, Upper U (k^2) n → t ≤ (n : ℝ) - closedCount U (k^2)

/-- The volume ωₘ of the Euclidean unit ball in dimension m. -/
noncomputable def shiftOmega (m : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)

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
        ((j : ℝ) / vol U) ^ (1 - 1 / (d : ℝ))⌋₊) < dir U j := by sorry

/-- Theorem 1.2. In each dimension d ≥ 2, for each bounded nonempty open set
of finite perimeter P a positive constant depending on the set works for
every k > 0. The Neumann rank below k² exceeds the Dirichlet count through
k² by at least a P k^(d−1). The Neumann rank may be infinite. -/
theorem theorem_1_2 (hd : 2 ≤ d)
    (U : Set (Space d)) (hU : Domain U) (hP : variation U < ⊤) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℝ, 0 < k → GapBound U k (a * area U * k^(d-1)) := by sorry

/-- Theorem 1.3. Fix a dimension d ≥ 2 and H > 0. Let U be a bounded nonempty
open set of volume V with k > 0. If U lies between parallel hyperplanes at
distance H/k, the Neumann rank below k² exceeds the Dirichlet count through
k² by at least c V k^d for a positive constant depending only on d and H.
The Neumann rank may be infinite. No perimeter assumption is needed. -/
theorem theorem_1_3 (hd : 2 ≤ d) {H : ℝ} (hH : 0 < H) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → ∀ k : ℝ, 0 < k →
      Slab U (H/k) → GapBound U k (c * vol U * k^d) := by sorry

/-- Section 1, Conjecture 2. One constant 0 < C ≤ 1/2 works for every bounded
nonempty open convex planar set of perimeter P and area V. For every integer
j ≥ 1 the Neumann value at j plus the integer part of C P √(j/(π V)) is
strictly below the j-th Dirichlet eigenvalue. -/
theorem corollary_planar :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1/2 ∧ ∀ U : Set (Space 2), Domain U → Convex ℝ U →
      ∀ j : ℕ, 1 ≤ j →
        mu U (j + ⌊C * area U * Real.sqrt ((j:ℝ)/(Real.pi * vol U))⌋₊) < dir U j := by sorry

/-- Section 1, convex case of Conjecture 1. In each dimension d ≥ 2 one
constant 0 < C ≤ 1 works for every bounded nonempty open convex set.
For every integer j ≥ 1 the Neumann value at j plus the integer part of
C d ω_{d−1} j^(1−1/d) / (2 ω_d^(1−2/d)) is strictly below the j-th Dirichlet
eigenvalue. Here ωₘ denotes the volume of the m-dimensional unit ball. -/
theorem corollary_dimension (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ C ≤ 1 ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      ∀ j : ℕ, 1 ≤ j →
        mu U (j + ⌊C * ((d:ℝ) * shiftOmega (d-1) /
          (2 * shiftOmega d ^ (1 - 2/(d:ℝ)))) * (j:ℝ) ^ (1 - 1/(d:ℝ))⌋₊) < dir U j := by sorry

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
        ∃ j : ℕ, J ≤ j ∧ 1 ≤ j ∧ dir U j < mu U (j + ⌊c * (j : ℝ) ^ β⌋₊) := by sorry

end Paper
end Gap
