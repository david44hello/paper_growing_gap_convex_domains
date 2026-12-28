-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.TracePair
public import Gap.Convex
public import Gap.PolarError
public import Gap.LocalPair

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ}

def sineIntegral (F : Space d × Space d × Space d → ℝ) (n z : Space d) :=
  ∫ p, ∫ q, F (n,p,q) * Real.sin ⟪q-p,z⟫ ∂surface d ∂surface d

/-- Uniform nonstationary phase on the product of spheres, with one derivative
in the frequency variable. The amplitude has a unit vector parameter. -/
def DoublePhase (d : ℕ) : Prop :=
  ∀ F : Space d × Space d × Space d → ℝ, ContDiff ℝ ∞ F →
    (∀ n v p q : Space d, ‖n‖ = 1 → ‖v‖ = 1 → ‖p‖ = 1 → ‖q‖ = 1 →
      (p,q) ∈ tsupport (fun t : Space d × Space d => F (n,t)) →
      (1:ℝ)/2 ≤ ‖v - ⟪v,p⟫ • p‖^2 + ‖v - ⟪v,q⟫ • q‖^2) →
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Space d, ‖n‖ = 1 → ∀ z : Space d,
      |sineIntegral F n z| ≤ C / (1 + ‖z‖)^m ∧
      ‖fderiv ℝ (sineIntegral F n) z‖ ≤ C / (1 + ‖z‖)^m

abbrev scalar (n z : Space d) := pairingKernel (surface d) radial window₀.b n z

theorem decay (D : DoublePhase d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Space d, ‖n‖ = 1 → ∀ z : Space d,
      |scalar n z| ≤ C / (1 + ‖z‖)^(d+2+1) ∧
      ‖fderiv ℝ (scalar n) z‖ ≤ C / (1 + ‖z‖)^(d+2+1) :=
  D amplitude (amplitude_smooth d) (fun n v p q _ => amplitude_gradient n v p q) (d+2+1)

theorem envelope (D : DoublePhase d) :
    ∃ g : Space d → ℝ, Integrable g ∧ ∀ n : Space d, ‖n‖ = 1 → ∀ z, |scalar n z| ≤ g z := by
  obtain ⟨C,_,h⟩ := decay D
  let m := d+2+1
  refine ⟨fun z => C / (1+‖z‖)^m, ?_, fun n hn z => (h n hn z).1⟩
  have hm : (Module.finrank ℝ (Space d) : ℝ) < (m : ℝ) := by
    simp only [Space, finrank_euclideanSpace_fin]
    exact_mod_cast (show d < m by unfold m; omega)
  have hi := (integrable_one_add_norm (μ := (volume : Measure (Space d))) hm).const_mul C
  refine hi.congr (ae_of_all _ fun x => ?_)
  change C * (1 + ‖x‖) ^ (-(m:ℝ)) = C / (1 + ‖x‖)^m
  rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖), Real.rpow_natCast, div_eq_mul_inv]

/-- Target of the half-space calculation in one direction. -/
def OneFlux (d : ℕ) : Prop :=
  ∃ n : Space d, ‖n‖ = 1 ∧ flux d = ∫ z in {z | 0 < ⟪n,z⟫}, scalar n z

theorem all_flux (h : OneFlux d) :
    ∀ n : Space d, ‖n‖ = 1 → flux d = ∫ z in {z | 0 < ⟪n,z⟫}, scalar n z := by
  obtain ⟨n,hn,he⟩ := h
  exact pairingKernel_halfSpace_of_unit (w := radial) (b := window₀.b) hn he

variable {U : Set (Space d)} {α : ℝ}

/-- Gauss–Green and the normalization of surface area for this representative. -/
structure Represents (U : Set (Space d)) (α : ℝ) (W : Boundary d) : Prop where
  area_eq : (W.measure α).real univ = area U
  gauss : GaussGreen U W α

structure ConvexSurface (U : Set (Space d)) (α : ℝ) (W : Boundary d)
    : Prop extends Represents U α W where
  support : W.Supporting
  planes : ∀ᵐ x ∂W.measure α, ∀ y ∈ U, ⟪W.N x,y-x⟫ ≤ 0
  projection : ∀ θ, ‖θ‖ = 1 → PolarAreaFormula U (W.measure α) W.N θ

def ConvexSurfaceInput (d : ℕ) (α : ℝ) : Prop :=
  ∀ U ∈ convexFamily d, ∃ W : Boundary d, ConvexSurface U α W

def FixedSurfaceInput (U : Set (Space d)) (α : ℝ) : Prop :=
  ∃ W : Boundary d, W.Tangent U ∧ Represents U α W ∧
    ∀ r : ℝ, ∀ hr : 0 < r, Represents (dilate r U) α (W.scaled r hr)

end Gap
