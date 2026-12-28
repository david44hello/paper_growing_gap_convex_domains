-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Green
public import Gap.PairAnalysis
public import Gap.NormalFlux

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ}

/-- Compact-parameter nonstationary phase for a vector amplitude, including
the first spatial derivative. This is the cosine analogue of DoublePhase. -/
def DoubleCos (d : ℕ) : Prop :=
  ∀ F : Space d × Space d × Space d → Space d, ContDiff ℝ ∞ F →
    (∀ n v p q : Space d, ‖n‖ = 1 → ‖v‖ = 1 → ‖p‖ = 1 → ‖q‖ = 1 →
      (p,q) ∈ tsupport (fun t : Space d × Space d => F (n,t)) →
      (1:ℝ)/2 ≤ ‖v - ⟪v,p⟫ • p‖^2 + ‖v - ⟪v,q⟫ • q‖^2) →
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Space d, ‖n‖ = 1 → ∀ z : Space d,
      let T := fun y => ∫ p, ∫ q, Real.cos ⟪q-p,y⟫ • F (n,p,q) ∂surface d ∂surface d
      ‖T z‖ ≤ C / (1 + ‖z‖)^m ∧ ‖fderiv ℝ T z‖ ≤ C / (1 + ‖z‖)^m

def fieldAmplitude (p : Space d × Space d × Space d) : Space d :=
  pairingFieldAmplitude radial window₀.b p.1 p.2.1 p.2.2 • (p.2.2 - p.2.1)

theorem fieldAmplitude_smooth (d : ℕ) : ContDiff ℝ ∞ (fieldAmplitude (d := d)) := by
  unfold fieldAmplitude pairingFieldAmplitude radial
  have hb := window₀.smooth
  have hw : ContDiff ℝ ∞ (fun t : ℝ => annularBump t) := annularBump.contDiff
  simp only [← real_inner_self_eq_norm_sq]
  have hn : ContDiff ℝ ∞ (fun p : Space d × Space d × Space d => p.1) := contDiff_fst
  have hp : ContDiff ℝ ∞ (fun p : Space d × Space d × Space d => p.2.1) := contDiff_snd.fst
  have hq : ContDiff ℝ ∞ (fun p : Space d × Space d × Space d => p.2.2) := contDiff_snd.snd
  have h := hq.sub hp
  have hs := h.inner ℝ h
  exact (((((hw.comp hs).mul (h.inner ℝ hn)).mul (hb.comp (hp.inner ℝ hn))).mul
    (hb.comp (hq.inner ℝ hn))).div_const 4).smul h

theorem fieldAmplitude_gradient (n v p q : Space d) (_hn : ‖n‖ = 1)
    (hv : ‖v‖ = 1) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hs : (p,q) ∈ tsupport (fun t : Space d × Space d => fieldAmplitude (n,t))) :
    (1:ℝ)/2 ≤ ‖v - ⟪v,p⟫ • p‖^2 + ‖v - ⟪v,q⟫ • q‖^2 := by
  apply amplitude_gradient n v p q hv hp hq
  refine closure_mono ?_ hs
  intro t ht
  change pairingFieldAmplitude radial window₀.b n t.1 t.2 • (t.2 - t.1) ≠ 0 at ht
  change pairingFieldAmplitude radial window₀.b n t.1 t.2 * ‖t.2-t.1‖^2 ≠ 0
  exact mul_ne_zero (fun he => ht (by rw [he, zero_smul]))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (fun he => ht (by rw [he, smul_zero]))))

theorem one_flux (hd : 2 ≤ d) (H : DoubleCos d) : OneFlux d := by
  let e := coordinateFrame hd
  let T := pairingField (surface d) radial window₀.b e.axis
  obtain ⟨C,_,h⟩ := H fieldAmplitude (fieldAmplitude_smooth d) fieldAmplitude_gradient (d+3)
  have heq : (fun y : Space d => ∫ p, ∫ q, Real.cos ⟪q-p,y⟫ •
      fieldAmplitude (e.axis,p,q) ∂surface d ∂surface d) = T := by
    funext y
    unfold T pairingField
    simp only [fieldAmplitude, mul_smul, smul_comm (Real.cos _)]
  specialize h e.axis e.norm_axis
  dsimp only at h
  rw [heq] at h
  have hu : ∀ᵐ p ∂surface d, p ∈ Metric.sphere (0 : Space d) 1 :=
    ae_mem_pairingSphereMeasure
  have hT : Differentiable ℝ T := fun z =>
    (hasFDerivAt_pairingField hu radial_cont window₀.smooth.continuous e.axis z).differentiableAt
  refine ⟨e.axis,e.norm_axis,?_⟩
  rw [flux_inversion]
  have hdiv := halfSpace_divergence (C₀ := C) (C₁ := C) e hT
    (fun z => by rw [← heq]; exact (h z).1) (fun z => (h z).2)
  refine Eq.trans ?_ (Eq.trans hdiv.symm ?_)
  · exact integral_congr_ae (ae_of_all _ fun y => (e.field_chart e.hemisphere_area y).symm)
  · exact integral_congr_ae (ae_of_all _ fun z =>
      (pairingKernel_eq_neg_trace_fderiv hu radial_cont window₀.smooth.continuous e.axis z).symm)

end Gap
