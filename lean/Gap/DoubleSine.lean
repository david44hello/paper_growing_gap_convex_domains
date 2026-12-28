-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.DoubleBound
public import Gap.PairAnalysis

/-!
# The scalar kernel and its frequency derivative (§4)

The only decay input is `DoubleBound` for smooth real amplitudes. Compactness
of the two spheres justifies Fubini and differentiation in the frequency.
Taking imaginary and real parts then gives the two estimates of `DoublePhase`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Gap

variable {d : ℕ}

namespace DoubleSine

private theorem restrict_spheres (d : ℕ) :
    ((surface d).prod (surface d)).restrict
      (Metric.sphere (0 : Space d) 1 ×ˢ Metric.sphere (0 : Space d) 1) =
    (surface d).prod (surface d) := by
  have hs : ∀ᵐ p ∂surface d, p ∈ Metric.sphere (0 : Space d) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using surface_norm d
  rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hs]

private theorem integrable_pair {V : Type*} [NormedAddCommGroup V]
    {f : Space d × Space d → V} (hf : Continuous f) :
    Integrable f ((surface d).prod (surface d)) := by
  have hc := isCompact_sphere (0 : Space d) 1
  rw [← restrict_spheres d]
  exact hf.continuousOn.integrableOn_compact (hc.prod hc)

/-- Convert the iterated integral from the decay input to a product integral
and pass a real-linear projection through it. -/
private theorem project_wave (L : ℂ →L[ℝ] ℝ) {A : Space d × Space d → ℝ}
    (hA : Continuous A) (z : Space d) :
    L (∫ p, ∫ q, (A (p,q) : ℂ) * Complex.exp ((⟪q-p,z⟫ : ℂ) * Complex.I)
      ∂surface d ∂surface d) =
    ∫ t, L ((A t : ℂ) * Complex.exp ((⟪t.2-t.1,z⟫ : ℂ) * Complex.I))
      ∂(surface d).prod (surface d) := by
  let f (t : Space d × Space d) := (A t : ℂ) * Complex.exp ((⟪t.2-t.1,z⟫ : ℂ) * Complex.I)
  have hi := integrable_pair (f := f) (by unfold f; fun_prop)
  exact (congrArg L (integral_prod _ hi).symm).trans (L.integral_comp_comm hi).symm

variable {F : Space d × Space d × Space d → ℝ}

private theorem sine_prod (hF : Continuous F) (n z : Space d) :
    sineIntegral F n z =
    ∫ t : Space d × Space d, F (n,t) * Real.sin ⟪t.2-t.1,z⟫
      ∂(surface d).prod (surface d) := by
  exact (integral_prod _ (integrable_pair
    (f := fun t : Space d × Space d => F (n,t) * Real.sin ⟪t.2-t.1,z⟫) (by fun_prop))).symm

private theorem sine_eq_im (hF : Continuous F) (n z : Space d) :
    sineIntegral F n z =
    (∫ p, ∫ q, (F (n,p,q) : ℂ) * Complex.exp ((⟪q-p,z⟫ : ℂ) * Complex.I)
      ∂surface d ∂surface d).im := by
  have h := project_wave Complex.imCLM (A := fun t => F (n,t)) (by fun_prop) z
  simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at h
  exact (sine_prod hF n z).trans h.symm

/-- Only continuity of the amplitude is needed here. The derivative is taken
with respect to the ambient frequency, with both sphere variables fixed. -/
private theorem derivative_eq_re (hF : Continuous F) (n z u : Space d) :
    fderiv ℝ (sineIntegral F n) z u =
    (∫ p, ∫ q, ((F (n,p,q) * ⟪q-p,u⟫ : ℝ) : ℂ) *
      Complex.exp ((⟪q-p,z⟫ : ℂ) * Complex.I) ∂surface d ∂surface d).re := by
  let G (x : Space d) (t : Space d × Space d) := F (n,t) * Real.sin ⟪t.2-t.1,x⟫
  let D (x : Space d) (t : Space d × Space d) :=
    F (n,t) • (Real.cos ⟪t.2-t.1,x⟫ • innerSL ℝ (t.2-t.1))
  have hG : Continuous (Function.uncurry G) := by unfold G; fun_prop
  have hD : Continuous (Function.uncurry D) := by unfold D; fun_prop
  have hd (x : Space d) (t : Space d × Space d) :
      HasFDerivAt (fun y => G y t) (D x t) x :=
    (innerSL ℝ (t.2-t.1)).hasFDerivAt.sin.const_mul _
  have hd' (x : Space d) (t : Space d × Space d) :
      fderiv ℝ (fun y => G y t) x = D x t := (hd x t).fderiv
  have hderiv : HasFDerivAt (sineIntegral F n)
      (∫ t, D z t ∂(surface d).prod (surface d)) z := by
    have heq : sineIntegral F n = fun x => ∫ t, G x t ∂(surface d).prod (surface d) :=
      funext (sine_prod hF n)
    rw [heq]
    have hc := isCompact_sphere (0 : Space d) 1
    have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
      (μ := (surface d).prod (surface d)) (F := G) (x₀ := z)
      Filter.univ_mem (hc.prod hc) (hc.prod hc).measurableSet
      (measure_ne_top _ _) Set.Subset.rfl hG.continuousOn
      (fun t _ x _ => (hd x t).differentiableAt.differentiableWithinAt)
      (by simp_rw [hd']; exact hD.continuousOn)
    simpa only [hd', restrict_spheres d] using h
  have hi := integrable_pair (f := D z)
    (hD.comp (continuous_const (y := z) |>.prodMk continuous_id))
  rw [hderiv.fderiv, ContinuousLinearMap.integral_apply hi u]
  have h := project_wave Complex.reCLM (A := fun t => F (n,t) * ⟪t.2-t.1,u⟫)
    (by fun_prop) z
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero] at h
  refine Eq.trans (integral_congr_ae ?_) h.symm
  filter_upwards with t
  change F (n,t) * (Real.cos ⟪t.2-t.1,z⟫ * ⟪t.2-t.1,u⟫) = _
  rw [mul_comm (Real.cos _), ← mul_assoc]

end DoubleSine

/-- Transfer uniform complex decay to the sine kernel and its Fréchet derivative.
The derivative amplitude depends on a unit direction, so its decay constant
is chosen before that direction and also bounds the operator norm. -/
theorem doublePhase_of_bound (hd : 2 ≤ d) (hb : DoubleBound d) : DoublePhase d := by
  intro F hF hgrad m
  let A (x : (Space d × Space d × Space d) × (Space d × Space d)) := F (x.1.1,x.2)
  let B (x : (Space d × Space d × Space d) × (Space d × Space d)) :=
    A x * ⟪x.2.2-x.2.1,x.1.2.1⟫
  have hA : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have hB : ContDiff ℝ ∞ B := by
    unfold B
    refine hA.mul ?_
    apply ContDiff.inner <;> fun_prop
  obtain ⟨C,hC,hval⟩ := hb A hA m
  obtain ⟨K,hK,hdir⟩ := hb B hB m
  -- A fixed unit vector fills the unused parameter slots in both families.
  obtain ⟨w,hw,_⟩ := unit_perp hd (0 : Space d)
  refine ⟨max C K, hC.trans (le_max_left _ _), fun n hn z => ?_⟩
  have hden : 0 ≤ (1 + ‖z‖)^m := by positivity
  constructor
  · rw [DoubleSine.sine_eq_im hF.continuous n z]
    exact (Complex.abs_im_le_norm _).trans
      ((hval n w w hn hw hw (hgrad n · · · hn) z).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hden))
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm
      (div_nonneg (hK.trans (le_max_right _ _)) hden)
    intro u hu
    have hs : tsupport (fun t : Space d × Space d => B ((n,u,w),t)) ⊆
        tsupport (fun t : Space d × Space d => F (n,t)) :=
      tsupport_mul_subset_left (f := fun t : Space d × Space d => F (n,t))
        (g := fun t => ⟪t.2-t.1,u⟫)
    have h := hdir n u w hn hu hw
      (fun v p q hv hp hq ht => hgrad n v p q hn hv hp hq (hs ht)) z
    rw [Real.norm_eq_abs, DoubleSine.derivative_eq_re hF.continuous n z u]
    exact (Complex.abs_re_le_norm _).trans
      (h.trans (div_le_div_of_nonneg_right (le_max_right _ _) hden))

end Gap
