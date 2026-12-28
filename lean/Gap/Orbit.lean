-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

namespace Orbit

variable {X P ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Vector fields generating measure-preserving motions on a compact support. -/
structure Frame (μ : Measure X) (ι : Type*) where
  act : ι → ℝ → X → X
  vf : ι → X → X
  at_zero : ∀ i x, act i 0 x = x
  smooth : ∀ i, ContDiff ℝ ∞ (fun u : ℝ × X => act i u.1 u.2)
  vf_smooth : ∀ i, ContDiff ℝ ∞ (vf i)
  deriv : ∀ i x, HasDerivAt (fun t => act i t x) (vf i x) 0
  preserve : ∀ i t, MeasurePreserving (act i t) μ μ

variable {μ : Measure X}

def diff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Frame μ ι) (i : ι) (f : X → Y) (x : X) := fderiv ℝ f x (F.vf i x)

def regular [Fintype ι] (F : Frame μ ι) (S : Set X) (η : ℝ) (a : X → ℂ) (φ : X → ℝ) :=
  ∀ x ∈ S, x ∈ tsupport a → η ≤ ∑ i, (diff F i φ x)^2

def uniform [Fintype ι] (F : Frame μ ι) (S : Set X) (K : Set P)
    (a : P × X → ℂ) (φ : P × X → ℝ) : Prop :=
  ∀ m : ℕ, ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ K, regular F S η (fun x => a (p,x)) (fun x => φ (p,x)) →
      ∀ R : ℝ, 1 ≤ R →
        ‖∫ x, a (p,x) * Complex.exp ((↑(R * φ (p,x)) : ℂ) * Complex.I) ∂μ‖ ≤ C * R⁻¹ ^ m

end Orbit
end Gap
