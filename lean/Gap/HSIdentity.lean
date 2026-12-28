-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Filter

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Parseval for one square-integrable row. Since the complex inner product is
conjugate-linear on the left, the vector representing the row is its conjugate. -/
theorem hasSum_kernel_row_sq (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (k : X → ℂ) (hk : MemLp k 2 μ) :
    HasSum (fun i => ‖∫ q, k q * basis i q ∂μ‖ ^ 2) (∫ q, ‖k q‖ ^ 2 ∂μ) := by
  let r := hk.star.toLp (star k)
  have hr : ⇑r =ᵐ[μ] star k := hk.star.coeFn_toLp
  have hnorm : ‖r‖ ^ 2 = ∫ q, ‖k q‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with q hq
    rw [real_inner_self_eq_norm_sq, hq, Pi.star_apply, norm_star]
  rw [← hnorm]
  refine (basis.hasSum_norm_inner_sq r).congr_fun ?_
  intro i
  have hcoeff : inner ℂ r (basis i) = ∫ q, k q * basis i q ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with q hq
    rw [RCLike.inner_apply']
    change star (r q) * basis i q = _
    rw [hq, Pi.star_apply, star_star]
  rw [norm_inner_symm (basis i) r, hcoeff]

variable [Countable ι]

/-- The Hilbert–Schmidt formula for the images of a countable Hilbert basis.
We need measurable rows almost everywhere and an integrable squared norm on
the product. Each basis image may have its own exceptional null set. -/
theorem hasSum_norm_sq_kernel [SFinite μ] (K : X → X → ℂ)
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (g : ι → Lp ℂ 2 μ)
    (hK : ∀ᵐ p ∂μ, AEStronglyMeasurable (K p) μ)
    (hK₂ : Integrable (fun t : X × X => ‖K t.1 t.2‖ ^ 2) (μ.prod μ))
    (hg : ∀ i, ∀ᵐ p ∂μ, g i p = ∫ q, K p q * basis i q ∂μ) :
    HasSum (fun i => ‖g i‖ ^ 2) (∫ t, ‖K t.1 t.2‖ ^ 2 ∂μ.prod μ) := by
  let F (i : ι) (p : X) := ‖g i p‖ ^ 2
  let E (p : X) := ∫ q, ‖K p q‖ ^ 2 ∂μ
  have hrow : ∀ᵐ p ∂μ, HasSum (fun i => F i p) (E p) := by
    filter_upwards [hK, hK₂.prod_right_ae, ae_all_iff.mpr hg]
      with p hmeas hint hp
    have hmem : MemLp (K p) 2 μ := (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
    exact (hasSum_kernel_row_sq basis (K p) hmem).congr_fun fun i =>
      congrArg (fun z : ℂ => ‖z‖ ^ 2) (hp i)
  -- The terms are nonnegative, so their sum is itself an integrable bound.
  have hE : Integrable E μ := hK₂.integral_prod_left
  have hsum : HasSum (fun i => ∫ p, F i p ∂μ) (∫ p, E p ∂μ) :=
    hasSum_integral_of_dominated_convergence (F := F) F
      (fun i => (Lp.aestronglyMeasurable (g i)).norm.pow 2)
      (fun _ => ae_of_all _ fun _ => (Real.norm_of_nonneg (sq_nonneg _)).le)
      (hrow.mono fun _ hp => hp.summable)
      (hE.congr (hrow.mono fun _ hp => hp.tsum_eq.symm)) hrow
  rw [integral_prod _ hK₂]
  refine hsum.congr_fun ?_
  intro i
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, F]

/-- Diagonal case with real eigenvalues. This also proves summability, without
an assumption on the trace or a separate bound on the eigenvalues. -/
theorem hilbertSchmidt_hasSum [SFinite μ] (K : X → X → ℂ)
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (e : ι → ℝ)
    (hK : ∀ᵐ p ∂μ, AEStronglyMeasurable (K p) μ)
    (hK₂ : Integrable (fun t : X × X => ‖K t.1 t.2‖ ^ 2) (μ.prod μ))
    (he : ∀ i, ∀ᵐ p ∂μ, (e i : ℂ) * basis i p = ∫ q, K p q * basis i q ∂μ) :
    HasSum (fun i => (e i) ^ 2) (∫ t, ‖K t.1 t.2‖ ^ 2 ∂μ.prod μ) := by
  have hg (i : ι) : ∀ᵐ p ∂μ,
      ((e i : ℂ) • basis i : Lp ℂ 2 μ) p = ∫ q, K p q * basis i q ∂μ := by
    filter_upwards [Lp.coeFn_smul (e i : ℂ) (basis i), he i] with p hp hi
    exact hp.trans hi
  refine (hasSum_norm_sq_kernel K basis (fun i => (e i : ℂ) • basis i) hK hK₂ hg).congr_fun ?_
  intro i
  rw [norm_smul, basis.orthonormal.1 i, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]

variable [TopologicalSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

/-- For a continuous kernel, integrability of the squared norm on the product
and the almost-everywhere eigenfunction equations give the spectral identity. -/
theorem hilbertSchmidt_identity (K : X → X → ℂ)
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (e : ι → ℝ)
    (hK : Continuous (fun t : X × X => K t.1 t.2))
    (hK₂ : Integrable (fun t : X × X => ‖K t.1 t.2‖ ^ 2) (μ.prod μ))
    (he : ∀ i, ∀ᵐ p ∂μ, (e i : ℂ) * basis i p = ∫ q, K p q * basis i q ∂μ) :
    (∑' i, (e i) ^ 2) = ∫ t, ‖K t.1 t.2‖ ^ 2 ∂μ.prod μ := by
  have hrow (p : X) : Continuous (K p) :=
    hK.comp (continuous_const.prodMk continuous_id)
  exact (hilbertSchmidt_hasSum K basis e (ae_of_all _ fun p =>
    (hrow p).aestronglyMeasurable) hK₂ he).tsum_eq

/-- A compact set of full measure, such as the frequency sphere, suffices for
square integrability of a continuous kernel. No global bound is needed. -/
theorem hilbertSchmidt_identity_of_compact [SecondCountableTopology X] [T2Space X]
    (K : X → X → ℂ)
    (basis : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (e : ι → ℝ)
    (hK : Continuous (fun t : X × X => K t.1 t.2))
    {s : Set X} (hs : IsCompact s) (hμ : ∀ᵐ p ∂μ, p ∈ s)
    (he : ∀ i, ∀ᵐ p ∂μ, (e i : ℂ) * basis i p = ∫ q, K p q * basis i q ∂μ) :
    (∑' i, (e i) ^ 2) = ∫ t, ‖K t.1 t.2‖ ^ 2 ∂μ.prod μ := by
  refine hilbertSchmidt_identity K basis e hK ?_ he
  have hprod : (μ.prod μ).restrict (s ×ˢ s) = μ.prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hμ]
  rw [← hprod]
  exact (hK.norm.pow 2).continuousOn.integrableOn_compact (hs.prod hs)

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]

/-- Unit-frequency form for a finite measure carried by the sphere. This also
applies to compression to a measurable subset using the restricted measure. -/
theorem hilbertSchmidt_identity_of_sphere
    (K : E → E → ℂ) (basis : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (e : ι → ℝ)
    (hK : Continuous (fun t : E × E => K t.1 t.2))
    (hν : ∀ᵐ p ∂ν, ‖p‖ = 1)
    (he : ∀ i, ∀ᵐ p ∂ν, (e i : ℂ) * basis i p = ∫ q, K p q * basis i q ∂ν) :
    (∑' i, (e i) ^ 2) = ∫ t, ‖K t.1 t.2‖ ^ 2 ∂ν.prod ν := by
  refine hilbertSchmidt_identity_of_compact K basis e hK (isCompact_sphere (0 : E) 1) ?_ he
  simpa only [Metric.mem_sphere, dist_zero_right] using hν

/-- Operator form on the sphere. Here the kernel representation holds almost
everywhere for each input, and the eigenvector equations are equalities in L². -/
theorem hilbertSchmidt_identity_of_sphere_operator
    (K : E → E → ℂ) (basis : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (ev : ι → ℝ)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (hK : Continuous (fun t : E × E => K t.1 t.2))
    (hν : ∀ᵐ p ∂ν, ‖p‖ = 1)
    (hT : ∀ f, ∀ᵐ p ∂ν, T f p = ∫ q, K p q * f q ∂ν)
    (he : ∀ i, T (basis i) = (ev i : ℂ) • basis i) :
    (∑' i, (ev i) ^ 2) = ∫ t, ‖K t.1 t.2‖ ^ 2 ∂ν.prod ν := by
  refine hilbertSchmidt_identity_of_sphere K basis ev hK hν ?_
  intro i
  have hi := hT (basis i)
  rw [he i] at hi
  filter_upwards [Lp.coeFn_smul (ev i : ℂ) (basis i), hi] with p hp hpi
  exact hp.symm.trans hpi

end Gap
