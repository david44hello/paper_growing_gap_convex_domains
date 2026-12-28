-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.DoubleBound
public import Gap.Half

/-!
# Vector cosine decay for the boundary pairing in §4

The scalar estimate `DoubleBound` is the analytic input. For fixed normal
`n`, continuity in the sphere variables suffices for differentiation under
the integral. Joint smoothness and the lower bound on the phase gradient
enter only when applying `DoubleBound` to the two families of components.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped RealInnerProductSpace ContDiff

namespace Gap

variable {d : ℕ}

namespace DoubleVector

/- The integration measure is concentrated on a compact set. The amplitude
itself only needs to be continuous for the integral identities below. -/
private theorem restrict_pair :
    ((surface d).prod (surface d)).restrict
      (Metric.sphere (0 : Space d) 1 ×ˢ Metric.sphere (0 : Space d) 1) =
      (surface d).prod (surface d) := by
  have hs : ∀ᵐ p ∂surface d, p ∈ Metric.sphere (0 : Space d) 1 := by
    simpa [Metric.mem_sphere] using surface_norm d
  rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hs]

private theorem integrable_pair {V : Type*} [NormedAddCommGroup V]
    {f : Space d × Space d → V} (hf : Continuous f) :
    Integrable f ((surface d).prod (surface d)) := by
  have hc := isCompact_sphere (0 : Space d) 1
  rw [← restrict_pair]
  exact hf.continuousOn.integrableOn_compact (hc.prod hc)

private theorem project_pair {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (L : V →L[ℝ] ℝ) {g : Space d × Space d → V} (hg : Continuous g) :
    L (∫ p, ∫ q, g (p,q) ∂surface d ∂surface d) =
      ∫ t, L (g t) ∂(surface d).prod (surface d) := by
  have hi := integrable_pair hg
  rw [← integral_prod g hi, ← L.integral_comp_comm hi]

private def field (F : Space d × Space d → Space d) (z : Space d) : Space d :=
  ∫ p, ∫ q, Real.cos ⟪q-p,z⟫ • F (p,q) ∂surface d ∂surface d

private def differential (F : Space d × Space d → Space d) (z : Space d)
    (t : Space d × Space d) : Space d →L[ℝ] Space d :=
  (-Real.sin ⟪t.2-t.1,z⟫ • innerSL ℝ (t.2-t.1)).smulRight (F t)

variable {F : Space d × Space d → Space d}

private theorem differential_cont (hF : Continuous F) :
    Continuous (Function.uncurry (differential F)) := by
  apply (StrongDual.smulRightL ℝ (Space d) (Space d)).continuous₂.comp₂
  · fun_prop
  · exact hF.comp continuous_snd

/-- Fubini puts the two integrations on a single compact domain where both
the integrand and its spatial derivative are jointly continuous. -/
private theorem pair_hasFDerivAt
    {G : Space d → Space d × Space d → Space d}
    {D : Space d → Space d × Space d → Space d →L[ℝ] Space d}
    (hG : Continuous (Function.uncurry G)) (hD : Continuous (Function.uncurry D))
    (hd : ∀ y t, HasFDerivAt (fun x => G x t) (D y t) y) (z : Space d) :
    HasFDerivAt (fun y => ∫ p, ∫ q, G y (p,q) ∂surface d ∂surface d)
      (∫ t, D z t ∂(surface d).prod (surface d)) z := by
  have he (y : Space d) : (∫ t, G y t ∂(surface d).prod (surface d)) =
      ∫ p, ∫ q, G y (p,q) ∂surface d ∂surface d :=
    integral_prod (G y) (integrable_pair
      (hG.comp (continuous_const (y := y) |>.prodMk continuous_id)))
  simp_rw [← he]
  have hd' (y : Space d) (t : Space d × Space d) :
      fderiv ℝ (fun x => G x t) y = D y t := (hd y t).fderiv
  have hc := isCompact_sphere (0 : Space d) 1
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ)
    (μ := (surface d).prod (surface d)) (F := G) (x₀ := z) Filter.univ_mem
    (hc.prod hc) (hc.prod hc).measurableSet (measure_ne_top _ _) Set.Subset.rfl
    hG.continuousOn (fun t _ y _ => (hd y t).differentiableAt.differentiableWithinAt)
    (by simp_rw [hd']; exact hD.continuousOn)
  simpa only [hd', restrict_pair] using h

private theorem field_hasFDerivAt (hF : Continuous F) (z : Space d) :
    HasFDerivAt (field F)
      (∫ t, differential F z t ∂(surface d).prod (surface d)) z := by
  refine pair_hasFDerivAt (G := fun y t => Real.cos ⟪t.2-t.1,y⟫ • F t)
    ?_ (differential_cont hF) ?_ z
  · fun_prop
  · intro y t
    exact (innerSL ℝ (t.2 - t.1)).hasFDerivAt.cos.smul_const (F t)

private def wave (a : Space d × Space d → ℝ) (z : Space d) : ℂ :=
  ∫ p, ∫ q, (a (p,q) : ℂ) * Complex.exp ((⟪q-p,z⟫ : ℂ) * Complex.I) ∂surface d ∂surface d

private theorem project_wave (L : ℂ →L[ℝ] ℝ) {a : Space d × Space d → ℝ}
    (ha : Continuous a) (z : Space d) :
    L (wave a z) = ∫ t, L ((a t : ℂ) * Complex.exp ((⟪t.2-t.1,z⟫ : ℂ) * Complex.I))
      ∂(surface d).prod (surface d) :=
  project_pair L (g := fun t => (a t : ℂ) *
    Complex.exp ((⟪t.2-t.1,z⟫ : ℂ) * Complex.I)) (by fun_prop)

/-- Projecting the cosine field onto a real test vector takes the real part
of the scalar integral with the corresponding component of the amplitude. -/
private theorem field_component (hF : Continuous F) (z w : Space d) :
    ⟪field F z,w⟫ = (wave (fun t => ⟪F t,w⟫) z).re := by
  rw [real_inner_comm]
  change innerSL ℝ w (field F z) = Complex.reCLM (wave _ z)
  rw [project_wave Complex.reCLM (hF.inner continuous_const)]
  unfold field
  rw [project_pair (innerSL ℝ w) (g := fun t => Real.cos ⟪t.2-t.1,z⟫ • F t) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (F t) w,
    Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  exact mul_comm _ _

/-- Differentiation in direction u contributes the phase factor paired with u.
The derivative of cosine gives the negative imaginary part. -/
private theorem derivative_component (hF : Continuous F) (z u w : Space d) :
    ⟪fderiv ℝ (field F) z u,w⟫ =
      -(wave (fun t => ⟪F t,w⟫ * ⟪t.2-t.1,u⟫) z).im := by
  have hc : Continuous (differential F z) := by
    apply (StrongDual.smulRightL ℝ (Space d) (Space d)).continuous₂.comp₂
    · fun_prop
    · exact hF
  have ha : Continuous (fun t => ⟪F t,w⟫ * ⟪t.2-t.1,u⟫) := by fun_prop
  have hi := integrable_pair hc
  have hu : Integrable (fun t => differential F z t u) ((surface d).prod (surface d)) :=
    (ContinuousLinearMap.apply ℝ (Space d) u).integrable_comp hi
  rw [real_inner_comm, (field_hasFDerivAt hF z).fderiv, ContinuousLinearMap.integral_apply hi u]
  change innerSL ℝ w (∫ t, differential F z t u ∂(surface d).prod (surface d)) =
    -Complex.imCLM (wave _ z)
  rw [← (innerSL ℝ w).integral_comp_comm hu, project_wave Complex.imCLM ha,
    ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change ⟪w,(-Real.sin ⟪t.2-t.1,z⟫ * ⟪t.2-t.1,u⟫) • F t⟫ = _
  simp only [real_inner_smul_right, real_inner_comm (F t) w, Complex.imCLM_apply,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  ring

private theorem norm_le_of_components {x : Space d} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w : Space d, ‖w‖ = 1 → ⟪x,w⟫ ≤ C) : ‖x‖ ≤ C := by
  by_cases hx : ‖x‖ = 0
  · rwa [hx]
  specialize h (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
    mul_self_div_self] at h

/-- Vanishing wherever the vector amplitude vanishes suffices for inclusion
of closed supports, even after multiplying by a directional phase factor. -/
private theorem support_subset {a : Space d × Space d → ℝ} (h : ∀ t, F t = 0 → a t = 0) :
    tsupport a ⊆ tsupport F := by
  apply closure_mono
  exact fun t ht hzero => ht (h t hzero)

end DoubleVector

open DoubleVector in
/-- The only oscillatory estimate used is DoubleBound. Smoothness of the
given vector amplitude supplies the two smooth scalar families, and its
support condition passes to both. Their constants are uniform in the normal,
the differentiation direction and the component being tested. -/
theorem doubleCos_of_bound (hd : 2 ≤ d) (hb : DoubleBound d) : DoubleCos d := by
  intro F hF hgrad m
  let a := fun t : (Space d × Space d × Space d) × (Space d × Space d) =>
    ⟪F (t.1.1,t.2),t.1.2.2⟫
  let b := fun t : (Space d × Space d × Space d) × (Space d × Space d) =>
    a t * ⟪t.2.2-t.2.1,t.1.2.1⟫
  have ha : ContDiff ℝ ∞ a :=
    (hF.comp (contDiff_fst.fst.prodMk contDiff_snd)).inner ℝ contDiff_fst.snd.snd
  have hb' : ContDiff ℝ ∞ b :=
    ha.mul ((contDiff_snd.snd.sub contDiff_snd.fst).inner ℝ contDiff_fst.snd.fst)
  obtain ⟨A,hA,estA⟩ := hb a ha m
  obtain ⟨B,hB,estB⟩ := hb b hb' m
  refine ⟨max A B, le_max_of_le_left hA, ?_⟩
  intro n hn z
  let f := fun t : Space d × Space d => F (n,t)
  have hf : Continuous f := by unfold f; fun_prop
  change ‖field f z‖ ≤ max A B / (1 + ‖z‖)^m ∧
    ‖fderiv ℝ (field f) z‖ ≤ max A B / (1 + ‖z‖)^m
  constructor
  · refine norm_le_of_components (by positivity) fun w hw => ?_
    -- The value amplitude ignores u. Choose one unit vector for that slot.
    obtain ⟨u,hu,_⟩ := unit_perp hd n
    have hs : tsupport (fun t => a ((n,u,w),t)) ⊆ tsupport f := by
      apply support_subset
      intro t ht
      change ⟪f t,w⟫ = 0
      rw [ht, inner_zero_left]
    have h := estA n u w hn hu hw
      (fun v p q hv hp hq ht => hgrad n v p q hn hv hp hq (hs ht)) z
    rw [DoubleVector.field_component hf]
    exact (Complex.re_le_norm _).trans (h.trans
      (div_le_div_of_nonneg_right (le_max_left A B) (by positivity)))
  · refine ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity) ?_
    intro u w hu hw
    have hs : tsupport (fun t => b ((n,u,w),t)) ⊆ tsupport f := by
      apply support_subset
      intro t ht
      change ⟪f t,w⟫ * ⟪t.2-t.1,u⟫ = 0
      rw [ht, inner_zero_left, zero_mul]
    have h := estB n u w hn hu hw
      (fun v p q hv hp hq ht => hgrad n v p q hn hv hp hq (hs ht)) z
    change ⟪fderiv ℝ (field f) z u,w⟫ ≤ _
    rw [derivative_component hf]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (h.trans
      (div_le_div_of_nonneg_right (le_max_right A B) (by positivity))))

end Gap
