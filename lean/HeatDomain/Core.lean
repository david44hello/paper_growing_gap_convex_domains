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

end Gap
end
