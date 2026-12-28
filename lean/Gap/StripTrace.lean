-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

variable {X ι : Type*} [MeasurableSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ]

open Finset Real in
/-- Pointwise Cauchy-Schwarz for a finite family of complex coefficients. -/
theorem nuclear_pointwise_bound (s : Finset ι) (f g : ι → ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∑ i ∈ s, ‖f i‖ ^ 2 ≤ A ^ 2)
    (hg : ∑ i ∈ s, ‖g i‖ ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, ‖star (f i) * g i‖ ≤ A * B := by
  simp only [norm_mul, norm_star]
  have hf' : Real.sqrt (∑ i ∈ s, ‖f i‖ ^ 2) ≤ A := by
    exact (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq hA)
  have hg' : Real.sqrt (∑ i ∈ s, ‖g i‖ ^ 2) ≤ B := by
    exact (Real.sqrt_le_sqrt hg).trans_eq (Real.sqrt_sq hB)
  exact
    (sum_mul_le_sqrt_mul_sqrt s (fun i => ‖f i‖) (fun i => ‖g i‖)).trans
      (mul_le_mul hf' hg' (Real.sqrt_nonneg _) hA)

/-- Nuclear trace estimate in complex norm on a finite measure space.
Integrability of the products suffices for the integral argument. -/
theorem nuclear_trace_norm_bound (s : Finset ι) (f g : ι → X → ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hint : ∀ i ∈ s, Integrable (fun x => star (f i x) * g i x) μ)
    (hf : ∀ᵐ x ∂μ, ∑ i ∈ s, ‖f i x‖ ^ 2 ≤ A ^ 2)
    (hg : ∀ᵐ x ∂μ, ∑ i ∈ s, ‖g i x‖ ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, ‖∫ x, star (f i x) * g i x ∂μ‖ ≤
      A * B * μ.real univ := by
  let p (i : ι) (x : X) : ℂ := star (f i x) * g i x
  have hp : ∀ i ∈ s, Integrable (fun x => ‖p i x‖) μ := by
    intro i hi
    exact (hint i hi).norm
  calc
    ∑ i ∈ s, ‖∫ x, p i x ∂μ‖
        ≤ ∑ i ∈ s, ∫ x, ‖p i x‖ ∂μ := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact norm_integral_le_integral_norm (p i)
    _ = ∫ x, ∑ i ∈ s, ‖p i x‖ ∂μ := by
          exact (integral_finsetSum s hp).symm
    _ ≤ ∫ _x : X, A * B ∂μ := by
          refine integral_mono_ae (integrable_finsetSum s hp)
            (integrable_const _) ?_
          filter_upwards [hf, hg] with x hfx hgx
          exact nuclear_pointwise_bound s (fun i => f i x) (fun i => g i x)
            hA hB hfx hgx
    _ = A * B * μ.real univ := by
          rw [integral_const, smul_eq_mul, mul_comm]

/-- Absolute real diagonal trace bound for finite eigenvector test sums. -/
theorem nuclear_trace_bound (s : Finset ι) (f g : ι → X → ℂ)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hint : ∀ i ∈ s, Integrable (fun x => star (f i x) * g i x) μ)
    (hf : ∀ᵐ x ∂μ, ∑ i ∈ s, ‖f i x‖ ^ 2 ≤ A ^ 2)
    (hg : ∀ᵐ x ∂μ, ∑ i ∈ s, ‖g i x‖ ^ 2 ≤ B ^ 2) :
    ∑ i ∈ s, |(∫ x, star (f i x) * g i x ∂μ).re| ≤
      A * B * μ.real univ := by
  refine le_trans ?_ (nuclear_trace_norm_bound s f g hA hB hint hf hg)
  refine Finset.sum_le_sum ?_
  intro i _
  exact Complex.abs_re_le_norm _

/-- Finite linear combinations of nuclear diagonal terms.
Coefficients equal to `1` or `-1` give the signed telescoping estimates
obtained by replacing cutoff factors one at a time. -/
theorem nuclear_trace_finset_sum_bound {κ : Type*}
    (s : Finset ι) (t : Finset κ)
    (c : κ → ℂ) (f g : κ → ι → X → ℂ)
    (A B : κ → ℝ)
    (hA : ∀ k ∈ t, 0 ≤ A k)
    (hB : ∀ k ∈ t, 0 ≤ B k)
    (hint : ∀ k ∈ t, ∀ i ∈ s,
      Integrable (fun x => star (f k i x) * g k i x) μ)
    (hf : ∀ k ∈ t, ∀ᵐ x ∂μ, ∑ i ∈ s, ‖f k i x‖ ^ 2 ≤ (A k) ^ 2)
    (hg : ∀ k ∈ t, ∀ᵐ x ∂μ, ∑ i ∈ s, ‖g k i x‖ ^ 2 ≤ (B k) ^ 2) :
    ∑ i ∈ s, |(∑ k ∈ t, c k *
      (∫ x, star (f k i x) * g k i x ∂μ)).re| ≤
      (∑ k ∈ t, ‖c k‖ * (A k * B k)) * μ.real univ := by
  let d (k : κ) (i : ι) : ℂ :=
    ∫ x, star (f k i x) * g k i x ∂μ
  have hd : ∀ k ∈ t, ∑ i ∈ s, ‖d k i‖ ≤ A k * B k * μ.real univ := by
    intro k hk
    exact nuclear_trace_norm_bound s (f k) (g k)
      (hA k hk) (hB k hk) (hint k hk) (hf k hk) (hg k hk)
  calc
    ∑ i ∈ s, |(∑ k ∈ t, c k * d k i).re|
        ≤ ∑ i ∈ s, ∑ k ∈ t, ‖c k * d k i‖ := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact (Complex.abs_re_le_norm _).trans
            (norm_sum_le t (fun k => c k * d k i))
    _ = ∑ k ∈ t, ∑ i ∈ s, ‖c k * d k i‖ := by
          rw [Finset.sum_comm]
    _ ≤ ∑ k ∈ t, ‖c k‖ * (A k * B k) * μ.real univ := by
          refine Finset.sum_le_sum ?_
          intro k hk
          calc
            ∑ i ∈ s, ‖c k * d k i‖
                = ‖c k‖ * ∑ i ∈ s, ‖d k i‖ := by
                    simp only [norm_mul, Finset.mul_sum]
            _ ≤ ‖c k‖ * (A k * B k * μ.real univ) :=
                  mul_le_mul_of_nonneg_left (hd k hk) (norm_nonneg _)
            _ = ‖c k‖ * (A k * B k) * μ.real univ :=
                  (mul_assoc _ _ _).symm
    _ = (∑ k ∈ t, ‖c k‖ * (A k * B k)) * μ.real univ := by
          rw [Finset.sum_mul]

end Gap
