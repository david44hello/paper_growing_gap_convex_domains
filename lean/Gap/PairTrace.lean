-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Filter

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Absolute integrability of every matrix element, including the diagonal
terms before multiplication by the eigenvalues. The tensor of two L² functions
is in L² of the product, so Cauchy–Schwarz applies there. -/
theorem hilbertSchmidt_integrable_form (B : X → X → ℂ)
    (hB : MemLp (fun t : X × X => B t.1 t.2) 2 (μ.prod μ)) (f g : Lp ℂ 2 μ) :
    Integrable (fun t : X × X => star (f t.1) * B t.1 t.2 * g t.2) (μ.prod μ) := by
  have hfg : MemLp (fun t : X × X => star (f t.1) * g t.2) 2 (μ.prod μ) := by
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
    · exact (Lp.aestronglyMeasurable f).comp_fst.star.mul
        (Lp.aestronglyMeasurable g).comp_snd
    · simp only [norm_mul, norm_star, mul_pow]
      exact (Lp.memLp f).norm.integrable_sq.mul_prod (Lp.memLp g).norm.integrable_sq
  apply (hfg.integrable_mul hB).congr
  filter_upwards with t
  exact mul_right_comm _ _ _

/-- Absolute integrability of the kernel pairing. Swapping variables preserves
the product measure, regardless of whether K is Hermitian. -/
theorem hilbertSchmidt_integrable_pairing [SFinite μ] (K B : X → X → ℂ)
    (hK : MemLp (fun t : X × X => K t.1 t.2) 2 (μ.prod μ))
    (hB : MemLp (fun t : X × X => B t.1 t.2) 2 (μ.prod μ)) :
    Integrable (fun t : X × X => B t.1 t.2 * K t.2 t.1) (μ.prod μ) :=
  hB.integrable_mul (hK.comp_measurePreserving Measure.measurePreserving_swap)

/- The inner product is conjugate linear in its first argument. Thus the vector
representing the functional f ↦ ∫ k f is the conjugate of the row k. -/
private theorem pairTrace_row_repr {k : X → ℂ} (hk : MemLp k 2 μ) :
    ∃ r : Lp ℂ 2 μ, (⇑r =ᵐ[μ] star k) ∧
      (∀ f : Lp ℂ 2 μ, inner ℂ r f = ∫ q, k q * f q ∂μ) ∧
      ‖r‖ ^ 2 = ∫ q, ‖k q‖ ^ 2 ∂μ := by
  let r := hk.star.toLp (star k)
  have hr : ⇑r =ᵐ[μ] star k := hk.star.coeFn_toLp
  refine ⟨r, hr, ?_, ?_⟩
  · intro f
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with q hq
    rw [RCLike.inner_apply']
    change star (r q) * f q = _
    rw [hq, Pi.star_apply, star_star]
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with q hq
    rw [real_inner_self_eq_norm_sq, hq, Pi.star_apply, norm_star]

/- Parseval for the mixed row product and for a summable majorant. The two
rows are independent here, with no symmetry or eigenfunction hypothesis. -/
private theorem pairTrace_row (v : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    {b k : X → ℂ} (hb : MemLp b 2 μ) (hk : MemLp k 2 μ) :
    HasSum (fun i => (∫ q, b q * v i q ∂μ) * star (∫ q, k q * v i q ∂μ))
      (∫ q, b q * star (k q) ∂μ) ∧
    HasSum (fun i => ‖∫ q, b q * v i q ∂μ‖ ^ 2 + ‖∫ q, k q * v i q ∂μ‖ ^ 2)
      ((∫ q, ‖b q‖ ^ 2 ∂μ) + ∫ q, ‖k q‖ ^ 2 ∂μ) := by
  obtain ⟨x, _, hx, hnx⟩ := pairTrace_row_repr hb
  obtain ⟨y, hy, hcy, hny⟩ := pairTrace_row_repr hk
  have hxy : inner ℂ x y = ∫ q, b q * star (k q) ∂μ := by
    rw [hx]
    apply integral_congr_ae
    filter_upwards [hy] with q hq
    rw [hq, Pi.star_apply]
  constructor
  · rw [← hxy]
    refine (v.hasSum_inner_mul_inner x y).congr_fun ?_
    intro i
    rw [← hx, ← hcy]
    exact congrArg (inner ℂ x (v i) * ·) (inner_conj_symm (v i) y)
  · rw [← hnx, ← hny]
    refine ((v.hasSum_norm_inner_sq x).add (v.hasSum_norm_inner_sq y)).congr_fun ?_
    intro i
    rw [norm_inner_symm (v i) x, norm_inner_symm (v i) y, hx, hcy]

variable [Countable ι]

/-- Hilbert–Schmidt pairing of two square-integrable kernels. For each basis
vector the two row integrals are its images under B and K. The squared row
norms give an integrable majorant after summing the coefficient estimates. -/
theorem hilbertSchmidt_kernelPairing [SFinite μ] (K B : X → X → ℂ)
    (v : HilbertBasis ι ℂ (Lp ℂ 2 μ))
    (hK : MemLp (fun t : X × X => K t.1 t.2) 2 (μ.prod μ))
    (hB : MemLp (fun t : X × X => B t.1 t.2) 2 (μ.prod μ)) :
    HasSum (fun i => ∫ p, (∫ q, B p q * v i q ∂μ) * star (∫ q, K p q * v i q ∂μ) ∂μ)
      (∫ p, ∫ q, B p q * star (K p q) ∂μ ∂μ) := by
  let C (A : X → X → ℂ) (i : ι) (p : X) := ∫ q, A p q * v i q ∂μ
  let F (i : ι) (p : X) := C B i p * star (C K i p)
  let D (i : ι) (p : X) := ‖C B i p‖ ^ 2 + ‖C K i p‖ ^ 2
  let E (p : X) := (∫ q, ‖B p q‖ ^ 2 ∂μ) + ∫ q, ‖K p q‖ ^ 2 ∂μ
  have hF (i : ι) : AEStronglyMeasurable (F i) μ := by
    have hv : AEStronglyMeasurable (fun t : X × X => v i t.2) (μ.prod μ) :=
      (Lp.aestronglyMeasurable (v i)).comp_snd
    exact (hB.aestronglyMeasurable.mul hv).integral_prod_right'.mul
      (hK.aestronglyMeasurable.mul hv).integral_prod_right'.star
  have hD (i : ι) : ∀ᵐ p ∂μ, ‖F i p‖ ≤ D i p := by
    filter_upwards with p
    dsimp only [F, D]
    rw [norm_mul, norm_star]
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg _) one_le_two) (norm_nonneg _))
      (two_mul_le_add_sq _ _)
  have hrow : ∀ᵐ p ∂μ,
      HasSum (fun i => F i p) (∫ q, B p q * star (K p q) ∂μ) ∧
      HasSum (fun i => D i p) (E p) := by
    filter_upwards [hB.aestronglyMeasurable.prodMk_left, hK.aestronglyMeasurable.prodMk_left,
      hB.norm.integrable_sq.prod_right_ae, hK.norm.integrable_sq.prod_right_ae]
      with p hbm hkm hbi hki
    exact pairTrace_row v ((memLp_two_iff_integrable_sq_norm hbm).mpr hbi)
      ((memLp_two_iff_integrable_sq_norm hkm).mpr hki)
  have hE : Integrable E μ :=
    hB.norm.integrable_sq.integral_prod_left.add hK.norm.integrable_sq.integral_prod_left
  exact hasSum_integral_of_dominated_convergence (F := F) D hF hD
    (hrow.mono fun _ hp => hp.2.summable)
    (hE.congr (hrow.mono fun _ hp => hp.2.tsum_eq.symm)) (hrow.mono fun _ hp => hp.1)

/-- The spectral pairing, including convergence. Hermitian symmetry exchanges
the arguments of K. The eigenfunction equations hold separately almost everywhere
for each i, and the eigenvalues are real. There is no symmetry condition on B. -/
theorem hilbertSchmidt_pairing_hasSum [SFinite μ] (K B : X → X → ℂ)
    (v : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (e : ι → ℝ)
    (hK : MemLp (fun t : X × X => K t.1 t.2) 2 (μ.prod μ))
    (hB : MemLp (fun t : X × X => B t.1 t.2) 2 (μ.prod μ))
    (hHerm : ∀ᵐ p ∂μ, ∀ᵐ q ∂μ, K q p = star (K p q))
    (he : ∀ i, ∀ᵐ p ∂μ, (e i : ℂ) * v i p = ∫ q, K p q * v i q ∂μ) :
    HasSum (fun i => (e i : ℂ) * (∫ p, ∫ q, star (v i p) * B p q * v i q ∂μ ∂μ))
      (∫ p, ∫ q, B p q * K q p ∂μ ∂μ) := by
  have hflip : (∫ p, ∫ q, B p q * K q p ∂μ ∂μ) =
      ∫ p, ∫ q, B p q * star (K p q) ∂μ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hHerm] with p hp
    apply integral_congr_ae
    filter_upwards [hp] with q hq
    rw [hq]
  rw [hflip]
  refine (hilbertSchmidt_kernelPairing K B v hK hB).congr_fun ?_
  intro i
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he i] with p hp
  have hre : star (e i : ℂ) = (e i : ℂ) := Complex.conj_ofReal _
  rw [← hp, star_mul, hre]
  simp only [mul_assoc, integral_const_mul]
  ring

variable [TopologicalSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- Section 4 pairing for continuous kernels with integrable squared norms on
the product space. No trace-class bound on the sequence e is needed. -/
theorem hilbertSchmidt_pairing [SFinite μ] (K B : X → X → ℂ)
    (v : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (e : ι → ℝ)
    (hK : Continuous (fun t : X × X => K t.1 t.2))
    (hB : Continuous (fun t : X × X => B t.1 t.2))
    (hK₂ : Integrable (fun t : X × X => ‖K t.1 t.2‖ ^ 2) (μ.prod μ))
    (hB₂ : Integrable (fun t : X × X => ‖B t.1 t.2‖ ^ 2) (μ.prod μ))
    (hHerm : ∀ p q, K q p = star (K p q))
    (he : ∀ i, ∀ᵐ p ∂μ, (e i : ℂ) * v i p = ∫ q, K p q * v i q ∂μ) :
    (∑' i, (e i : ℂ) * (∫ p, ∫ q, star (v i p) * B p q * v i q ∂μ ∂μ)) =
      ∫ p, ∫ q, B p q * K q p ∂μ ∂μ :=
  (hilbertSchmidt_pairing_hasSum K B v e
    ((memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).mpr hK₂)
    ((memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mpr hB₂)
    (ae_of_all _ fun p => ae_of_all _ (hHerm p)) he).tsum_eq

/-- For a finite measure carried by a compact set, continuity supplies both
square-integrability inputs on the product. -/
theorem hilbertSchmidt_pairing_of_compact [IsFiniteMeasure μ] [T2Space X]
    (K B : X → X → ℂ) (v : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (e : ι → ℝ)
    (hK : Continuous (fun t : X × X => K t.1 t.2))
    (hB : Continuous (fun t : X × X => B t.1 t.2))
    {s : Set X} (hs : IsCompact s) (hμ : ∀ᵐ p ∂μ, p ∈ s)
    (hHerm : ∀ p q, K q p = star (K p q))
    (he : ∀ i, ∀ᵐ p ∂μ, (e i : ℂ) * v i p = ∫ q, K p q * v i q ∂μ) :
    (∑' i, (e i : ℂ) * (∫ p, ∫ q, star (v i p) * B p q * v i q ∂μ ∂μ)) =
      ∫ p, ∫ q, B p q * K q p ∂μ ∂μ := by
  have hprod : (μ.prod μ).restrict (s ×ˢ s) = μ.prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hμ]
  refine hilbertSchmidt_pairing K B v e hK hB ?_ ?_ hHerm he
  · rw [← hprod]
    exact (hK.norm.pow 2).continuousOn.integrableOn_compact (hs.prod hs)
  · rw [← hprod]
    exact (hB.norm.pow 2).continuousOn.integrableOn_compact (hs.prod hs)

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν]

/-- Unit-sphere version with a kernel representation for T and eigenvector
equalities in L². This accepts the operator data of a spectral resolution. -/
theorem hilbertSchmidt_pairing_of_sphere_operator
    (K B : E → E → ℂ) (v : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (e : ι → ℝ)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (hK : Continuous (fun t : E × E => K t.1 t.2))
    (hB : Continuous (fun t : E × E => B t.1 t.2))
    (hν : ∀ᵐ p ∂ν, ‖p‖ = 1)
    (hHerm : ∀ p q, K q p = star (K p q))
    (hT : ∀ f, ∀ᵐ p ∂ν, T f p = ∫ q, K p q * f q ∂ν)
    (he : ∀ i, T (v i) = (e i : ℂ) • v i) :
    (∑' i, (e i : ℂ) * (∫ p, ∫ q, star (v i p) * B p q * v i q ∂ν ∂ν)) =
      ∫ p, ∫ q, B p q * K q p ∂ν ∂ν := by
  refine hilbertSchmidt_pairing_of_compact K B v e hK hB
    (isCompact_sphere (0 : E) 1) ?_ hHerm ?_
  · simpa only [Metric.mem_sphere, dist_zero_right] using hν
  · intro i
    have hi := hT (v i)
    rw [he i] at hi
    filter_upwards [Lp.coeFn_smul (e i : ℂ) (v i), hi] with p hp hpi
    exact hp.symm.trans hpi

end Gap
