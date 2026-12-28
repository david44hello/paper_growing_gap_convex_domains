-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

/-!
# Compact kernels and real spectral coordinates

The measure can be concentrated on any compact set, including a subset of a sphere.
Only the values of the kernel on the square of that set enter the operator.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction ComplexConjugate

namespace Gap

namespace KernelSpectrum

section Evaluation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Evaluation of the inner product on a compact continuous family of vectors. -/
private def evaluate (v : C(X, H)) : H →ₗ[ℂ] (X →ᵇ ℂ) where
  toFun f := BoundedContinuousFunction.mkOfCompact
    ⟨fun p => inner ℂ (v p) f, v.continuous.inner continuous_const⟩
  map_add' f g := by
    ext p
    exact inner_add_right _ _ _
  map_smul' c f := by
    ext p
    exact inner_smul_right _ _ _

/-- On the unit ball, the common modulus of continuity is controlled by that of `v`. -/
private theorem compact_evaluate (v : C(X, H)) : IsCompactOperator (evaluate v) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall _ zero_lt_one).2
  apply BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : ℂ) ‖v‖)
  · rintro _ p ⟨f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
    exact (norm_inner_le_norm (v p) f).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) hf).trans (v.norm_coe_le_norm p)
  · intro p
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (v.continuous.continuousAt (x := p)) ε hε
    refine ⟨δ, hδ, fun q hq => ?_⟩
    rintro ⟨_, f, hf, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hf
    change dist (inner ℂ (v p) f) (inner ℂ (v q) f) < ε
    rw [dist_eq_norm, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _) hf).trans_lt ?_
    rw [← dist_eq_norm, dist_comm]
    exact hd hq

end Evaluation

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {s : Set E}

/-- Pass from continuous functions on the support to ambient L². The extension by
zero also works when the compact set is empty. -/
private theorem lift_support (hs : IsCompact s) (hμ : ∀ᵐ x ∂μ, x ∈ s) :
    ∃ J : (s →ᵇ ℂ) →L[ℂ] Lp ℂ 2 μ, ∀ g, ∀ᵐ x ∂μ, ∀ hx : x ∈ s, J g x = g ⟨x, hx⟩ := by
  classical
  let ext (g : s →ᵇ ℂ) (x : E) := if hx : x ∈ s then g ⟨x, hx⟩ else (0 : ℂ)
  have hbound (g : s →ᵇ ℂ) : ∀ᵐ x ∂μ, ‖ext g x‖ ≤ ‖g‖ := by
    filter_upwards [hμ] with x hx
    simpa only [ext, dite_eq_left hx] using g.norm_coe_le_norm ⟨x, hx⟩
  have hmem (g : s →ᵇ ℂ) : MemLp (ext g) 2 μ := by
    have hm : Measurable (ext g) :=
      g.continuous.measurable.dite measurable_const hs.isClosed.measurableSet
    exact MemLp.of_bound hm.aestronglyMeasurable _ (hbound g)
  let L : (s →ᵇ ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun g => (hmem g).toLp (ext g)
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, hμ] with x hfg ha hf hg hx
        rw [hfg, ha, Pi.add_apply, hf, hg]
        simp only [ext, dite_eq_left hx, add_apply]
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [(hmem (c • g)).coeFn_toLp, Lp.coeFn_smul c ((hmem g).toLp _),
          (hmem g).coeFn_toLp, hμ] with x hcg ha hg hx
        rw [RingHom.id_apply, hcg, ha, Pi.smul_apply, hg]
        simp only [ext, dite_eq_left hx, smul_apply] }
  refine ⟨L.mkContinuous ((measureUnivNNReal μ : ℝ) ^ (2 : ℝ)⁻¹) ?_, ?_⟩
  · intro g
    have hle : ∀ᵐ x ∂μ, ‖L g x‖ ≤ ‖g‖ := by
      filter_upwards [(hmem g).coeFn_toLp, hbound g] with x he hb
      exact (congrArg norm he).le.trans hb
    simpa using Lp.norm_le_of_ae_bound (norm_nonneg g) hle
  · intro g
    filter_upwards [(hmem g).coeFn_toLp] with x he hx
    exact he.trans (dite_eq_left hx)

/-- Compactness uses continuity on the square of a full-measure compact set.
The rows are conjugated because the inner product is conjugate linear on the left.
No Hermitian symmetry is required for this step. -/
theorem compact_operator (K : E → E → ℂ)
    (hs : IsCompact s) (hμ : ∀ᵐ p ∂μ, p ∈ s)
    (hK : ContinuousOn (fun t : E × E => K t.1 t.2) (s ×ˢ s)) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsCompactOperator T ∧
      ∀ f, ∀ᵐ p ∂μ, T f p = ∫ q, K p q * f q ∂μ := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  obtain ⟨J, hJ⟩ := lift_support hs hμ
  let rows : C(s × s, ℂ) := ⟨fun t => conj (K t.1 t.2), by
    have hc := hK.comp_continuous
      (f := fun t : s × s => ((t.1 : E), (t.2 : E))) (by fun_prop)
      (fun t => ⟨t.1.property, t.2.property⟩)
    exact Complex.continuous_conj.comp hc⟩
  let b := ContinuousMap.isometryEquivBoundedOfCompact s ℂ
  let v : C(s, Lp ℂ 2 μ) :=
    ⟨fun p => J (b (rows.curry p)), J.continuous.comp (b.continuous.comp rows.curry.continuous)⟩
  have hc := compact_evaluate v
  refine ⟨J.comp (ContinuousLinearMap.mkOfIsCompactOperator hc), hc.clm_comp J, ?_⟩
  intro f
  filter_upwards [hμ, hJ (evaluate v f)] with p hp hpf
  refine (hpf hp).trans ?_
  change inner ℂ (v ⟨p, hp⟩) f = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hμ, hJ (b (rows.curry ⟨p, hp⟩))] with q hq hj
  have hrow : v ⟨p, hp⟩ q = conj (K p q) := hj hq
  rw [RCLike.inner_apply', hrow, starRingEnd_self_apply]

/-- Absolute integrability for Fubini. The product of the two densities in
different variables is in L² of the product measure. -/
private theorem form_integrable [SecondCountableTopology E] (K : E → E → ℂ)
    (hs : IsCompact s) (hμ : ∀ᵐ p ∂μ, p ∈ s)
    (hK : ContinuousOn (fun t : E × E => K t.1 t.2) (s ×ˢ s))
    (f g : Lp ℂ 2 μ) :
    Integrable (fun t : E × E => conj (f t.1) * K t.1 t.2 * g t.2) (μ.prod μ) := by
  have hprod : (μ.prod μ).restrict (s ×ˢ s) = μ.prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hμ]
  have hk : MemLp (fun t : E × E => K t.1 t.2) 2 (μ.prod μ) := by
    rw [← hprod]
    exact (memLp_two_iff_integrable_sq_norm
      (hK.aestronglyMeasurable_of_isCompact (hs.prod hs) (hs.prod hs).measurableSet)).mpr
        ((hK.norm.pow 2).integrableOn_compact (hs.prod hs))
  have hfg : MemLp (fun t : E × E => star (f t.1) * g t.2) 2 (μ.prod μ) := by
    refine (memLp_two_iff_integrable_sq_norm ?_).mpr ?_
    · exact (Lp.aestronglyMeasurable f).comp_fst.star.mul
        (Lp.aestronglyMeasurable g).comp_snd
    · simp only [norm_mul, norm_star, mul_pow]
      exact (Lp.memLp f).norm.integrable_sq.mul_prod (Lp.memLp g).norm.integrable_sq
  apply (hfg.integrable_mul hk).congr
  filter_upwards with t
  exact mul_right_comm _ _ _

/-- Hermitian symmetry is only used on the square of the support. -/
theorem selfAdjoint_of_action [SecondCountableTopology E] (K : E → E → ℂ)
    (hs : IsCompact s) (hμ : ∀ᵐ p ∂μ, p ∈ s)
    (hK : ContinuousOn (fun t : E × E => K t.1 t.2) (s ×ˢ s))
    (hHerm : ∀ p ∈ s, ∀ q ∈ s, K q p = star (K p q))
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hT : ∀ f, ∀ᵐ p ∂μ, T f p = ∫ q, K p q * f q ∂μ) : IsSelfAdjoint T := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (T f) g = inner ℂ f (T g)
  rw [L2.inner_def, L2.inner_def]
  have hi := form_integrable K hs hμ hK f g
  calc
    _ = ∫ p, ∫ q, conj (f q) * K q p * g p ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hT f, hμ] with p he hp
      rw [RCLike.inner_apply', he, ← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [hμ] with q hq
      rw [map_mul, hHerm p hp q hq]
      exact congrArg (· * g p) (mul_comm _ _)
    _ = ∫ q, ∫ p, conj (f q) * K q p * g p ∂μ ∂μ :=
      (integral_integral_swap (f := fun q p => conj (f q) * K q p * g p) hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hT g] with q he
      rw [RCLike.inner_apply', he, ← integral_const_mul]
      simp only [mul_assoc]

/-- A compact self-adjoint operator on ambient L² with the required action.
The measure may be atomic or zero. -/
theorem hermitian_operator [SecondCountableTopology E] (K : E → E → ℂ)
    (hs : IsCompact s) (hμ : ∀ᵐ p ∂μ, p ∈ s)
    (hK : ContinuousOn (fun t : E × E => K t.1 t.2) (s ×ˢ s))
    (hHerm : ∀ p ∈ s, ∀ q ∈ s, K q p = star (K p q)) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, IsCompactOperator T ∧ IsSelfAdjoint T ∧
      ∀ f, ∀ᵐ p ∂μ, T f p = ∫ q, K p q * f q ∂μ := by
  obtain ⟨T, hc, ha⟩ := compact_operator K hs hμ hK
  exact ⟨T, hc, selfAdjoint_of_action K hs hμ hK hHerm T ha, ha⟩

section Spectral

open Module End
open scoped Function

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Distinct unit basis vectors have distance at least one, so a separable
Hilbert space can have at most countably many of them. -/
private theorem countable_index [TopologicalSpace.SeparableSpace H]
    {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) : Countable ι := by
  let U (i : ι) := Metric.ball (v i) (1 / 2)
  have hdis : Pairwise (Disjoint on U) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have h : ‖inner ℂ (v i) (v i - v j)‖ ≤ ‖v i‖ * ‖v i - v j‖ :=
      norm_inner_le_norm _ _
    rw [inner_sub_right, hv.2 hij, sub_zero, inner_self_eq_norm_sq_to_K, hv.1 i] at h
    rw [dist_eq_norm, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num]
    simpa using h
  exact hdis.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

variable [CompleteSpace H]

/-- Diagonalize by taking a Hilbert basis in each closed eigenspace, including
the zero eigenspace. Mathlib's compact spectral theorem gives totality. Neither
separability nor infinite dimension is assumed in this version. -/
theorem eigenbasis (T : H →L[ℂ] H) (hc : IsCompactOperator T) (ha : IsSelfAdjoint T) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (ev : ι → ℝ),
      ∀ i, T (b i) = (ev i : ℂ) • b i := by
  classical
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha
  let V (z : ℂ) := eigenspace T.toLinearMap z
  have hcomplete (z : ℂ) : CompleteSpace (V z) :=
    (T.isClosed_eigenspace z).completeSpace_coe
  choose w b _ using fun z : ℂ => exists_hilbertBasis ℂ (V z)
  let ι := Σ z : ℂ, ↥(w z)
  let v : ι → H := fun i => (b i.1 i.2 : H)
  have hv : Orthonormal ℂ v :=
    hsym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun z => (b z).orthonormal)
  have htotal : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure, eq_bot_iff]
    refine le_trans (b := (⨆ z, V z)ᗮ) ?_
      (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hsym).le
    apply Submodule.orthogonal_le
    refine iSup_le fun z x hx => ?_
    let y : V z := ⟨x, hx⟩
    have hsum := (V z).subtypeL.hasSum ((b z).hasSum_repr y)
    refine mem_closure_of_tendsto hsum (Eventually.of_forall ?_)
    intro t
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨z, i⟩, rfl⟩)
  refine ⟨ι, HilbertBasis.mkOfOrthogonalEqBot hv htotal, fun i => i.1.re, ?_⟩
  intro i
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hi : v i ∈ V i.1 := (b i.1 i.2).property
  have hr : (i.1.re : ℂ) = i.1 := Complex.conj_eq_iff_re.mp
    (hsym.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector ⟨hi, hv.ne_zero i⟩))
  rw [hr]
  exact mem_eigenspace_iff.mp hi

/-- Infinite dimension is needed precisely to index the full basis by ℕ.
For L² of a finite Borel measure on Euclidean space, the local instance
`let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩` enables separability inference. -/
theorem eigenbasis_nat [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H) (hc : IsCompactOperator T) (ha : IsSelfAdjoint T)
    (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ (b : HilbertBasis ℕ ℂ H) (ev : ℕ → ℝ), ∀ i, T (b i) = (ev i : ℂ) • b i := by
  classical
  obtain ⟨ι, b, ev, he⟩ := eigenbasis T hc ha
  have : Countable ι := countable_index b.orthonormal
  have : Infinite ι := by
    refine ⟨fun hfin => ?_⟩
    let : Fintype ι := Fintype.ofFinite ι
    exact hinf b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  obtain ⟨e⟩ : Nonempty (ι ≃ ℕ) := nonempty_equiv_of_countable
  refine ⟨b.reindex e, ev ∘ e.symm, fun i => ?_⟩
  rw [HilbertBasis.reindex_apply]
  exact he _

end Spectral

end KernelSpectrum

end Gap
