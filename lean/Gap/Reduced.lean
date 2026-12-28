-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.TrialSpectrum
public import Gap.SurfaceScaling

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {α : ℝ} {U : Set (Space d)} {W : Boundary d}

/-- The Gauss–Green formula in a constant direction. We use bounded sets
and their bounded reduced boundaries so a smooth function may be tested
without imposing a condition at infinity. -/
def Divergence (U : Set (Space d)) (W : Boundary d) (α : ℝ) : Prop :=
  ∀ v : Space d, ∀ f : Space d → ℂ, ContDiff ℝ 1 f →
    (∫ x, (⟪v,W.N x⟫ : ℂ) * f x ∂W.measure α) = ∫ x in U, fderiv ℝ f x v

theorem exponential_gauss (h : Divergence U W α) : GaussGreen U W α := by
  intro z
  have hc : ContDiff ℝ 1 (Waves.wave z) := by
    have he := (Complex.ofRealCLM.comp ((innerSL ℝ).flip z)).contDiff (n := (1 : ℕ∞ω))
    exact (he.mul (contDiff_const (c := Complex.I))).cexp
  have he (x) : Complex.exp ((⟪z,x⟫:ℂ) * Complex.I) = Waves.wave z x := by
    rw [Waves.wave, real_inner_comm]
  unfold indicatorTransform
  simp_rw [he]
  rw [h z _ hc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Waves.fderiv_wave_apply, real_inner_self_eq_norm_sq, Complex.ofReal_pow]
  ring

/-- A reduced-boundary representative for an open set of finite perimeter.
The last field is convergence to the inner half-space on the unit ball. -/
structure Reduced (U : Set (Space d)) (α : ℝ) (W : Boundary d) : Prop where
  contained : W.B ⊆ closure U
  total : (W.measure α).real univ = area U
  divergence : Divergence U W α
  tangent : ∀ x ∈ W.B, Tendsto (FixedPatch.indicatorError U x (W.N x)) atTop (𝓝 0)

theorem Reduced.represents (h : Reduced U α W) : Represents U α W :=
  ⟨h.total,exponential_gauss h.divergence⟩

theorem Reduced.fixed (h : Reduced U α W) (hd : 2 ≤ d) : FixedSurfaceInput U α :=
  fixed_surface_of_tangent hd h.represents
    ((ae_restrict_mem W.measurable).mono fun _ hx => h.tangent _ hx)

end Gap
