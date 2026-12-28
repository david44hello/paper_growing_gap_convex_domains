-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

/-- Fubini for a countable family of nonnegative real functions whose
pointwise sum is integrable. Both termwise integrability and summability
of the integrals follow from the hypotheses. -/
theorem integrable_and_hasSum_integral_of_nonneg
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} {f : ι → X → ℝ} {g : X → ℝ}
    (hmeas : ∀ i, AEStronglyMeasurable (f i) μ)
    (hpos : ∀ i x, 0 ≤ f i x)
    (hg : Integrable g μ)
    (hs : ∀ᵐ x ∂μ, HasSum (fun i => f i x) (g x)) :
    (∀ i, Integrable (f i) μ) ∧
      HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, g x ∂μ) := by
  have hnorm (i : ι) (x : X) : ‖f i x‖ = f i x :=
    Real.norm_of_nonneg (hpos i x)
  have hint (i : ι) : Integrable (f i) μ := by
    refine hg.mono' (hmeas i) ?_
    filter_upwards [hs] with x hx
    rw [hnorm]
    exact (hx.summable.le_tsum i (fun k _ => hpos k x)).trans_eq hx.tsum_eq
  -- Every finite partial sum of the integrals is bounded by the
  -- integral of the pointwise sum.
  have habs : Summable (fun i => ∫ x, ‖f i x‖ ∂μ) := by
    simp_rw [hnorm]
    refine summable_of_sum_le (c := ∫ x, g x ∂μ)
      (fun i => integral_nonneg (hpos i)) fun s => ?_
    rw [← integral_finsetSum s (fun i _ => hint i)]
    refine integral_mono_ae (integrable_finsetSum s fun i _ => hint i) hg ?_
    filter_upwards [hs] with x hx
    exact (hx.summable.sum_le_tsum s
      (fun i _ => hpos i x)).trans_eq hx.tsum_eq
  have heq : g =ᵐ[μ] fun x => ∑' i, f i x :=
    hs.mono fun x hx => hx.tsum_eq.symm
  refine ⟨hint, ?_⟩
  rw [integral_congr_ae heq]
  exact hasSum_integral_of_summable_integral_norm hint habs

/-- Section 2. Pointwise Parseval identities imply absolute summability
and zero sum of the diagonal of the integrated plane-wave form.
The coefficient index may be any countable type. -/
theorem trace_zero_of_pointwise_parseval
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    {μ : Measure X} [IsFiniteMeasure μ] {d : ℕ}
    (a : ι → X → ℂ) (b : Fin d → ι → X → ℂ)
    (M : ℝ) (Mj : Fin d → ℝ) (e : ι → ℝ)
    (ha : ∀ i, AEStronglyMeasurable (a i) μ)
    (hb : ∀ j i, AEStronglyMeasurable (b j i) μ)
    (ha_sum : ∀ x, Summable (fun i => ‖a i x‖ ^ 2))
    (ha_tsum : ∀ x, ∑' i, ‖a i x‖ ^ 2 = M)
    (hb_sum : ∀ j x, Summable (fun i => ‖b j i x‖ ^ 2))
    (hb_tsum : ∀ j x, ∑' i, ‖b j i x‖ ^ 2 = Mj j)
    (hM : M = ∑ j, Mj j)
    (he : ∀ i, e i =
      ∫ x, (‖a i x‖ ^ 2 - ∑ j, ‖b j i x‖ ^ 2) ∂μ) :
    Summable e ∧ ∑' i, e i = 0 := by
  have hA (x : X) : HasSum (fun i => ‖a i x‖ ^ 2) M := by
    rw [← ha_tsum x]
    exact (ha_sum x).hasSum
  have hB (x : X) (s : Finset (Fin d)) :
      HasSum (fun i => ∑ j ∈ s, ‖b j i x‖ ^ 2)
        (∑ j ∈ s, Mj j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasSum_zero
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have h : HasSum (fun i => ‖b j i x‖ ^ 2) (Mj j) := by
        rw [← hb_tsum j x]
        exact (hb_sum j x).hasSum
      exact h.add ih
  have hBfull (x : X) :
      HasSum (fun i => ∑ j, ‖b j i x‖ ^ 2) M := by
    rw [hM]
    exact hB x Finset.univ
  -- Apply nonnegative Fubini separately to the two energies.
  obtain ⟨hintA, hsumA⟩ :=
    integrable_and_hasSum_integral_of_nonneg
      (μ := μ) (f := fun i x => ‖a i x‖ ^ 2) (g := fun _ => M)
      (fun i => (ha i).norm.pow 2)
      (fun i x => sq_nonneg _)
      (integrable_const M)
      (ae_of_all _ hA)
  obtain ⟨hintB, hsumB⟩ :=
    integrable_and_hasSum_integral_of_nonneg
      (μ := μ) (f := fun i x => ∑ j, ‖b j i x‖ ^ 2) (g := fun _ => M)
      (fun i => Finset.aestronglyMeasurable_fun_sum Finset.univ
        fun j _ => (hb j i).norm.pow 2)
      (fun i x => Finset.sum_nonneg fun j _ => sq_nonneg _)
      (integrable_const M)
      (ae_of_all _ hBfull)
  have hzero := hsumA.sub hsumB
  rw [sub_self] at hzero
  have heq : e = fun i =>
      (∫ x, ‖a i x‖ ^ 2 ∂μ) - (∫ x, (∑ j, ‖b j i x‖ ^ 2) ∂μ) := by
    funext i
    exact (he i).trans (integral_sub (hintA i) (hintB i))
  rw [heq]
  exact ⟨hzero.summable, hzero.tsum_eq⟩

end Gap
