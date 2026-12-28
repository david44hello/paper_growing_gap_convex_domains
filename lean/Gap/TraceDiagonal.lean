-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise

namespace PlaneWave

noncomputable section

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The plane wave at the spatial point `x`, as a function of frequency. -/
def a (x p : E d) : ℂ :=
  Complex.exp ((⟪p, x⟫ : ℂ) * Complex.I)

/-- The coordinate-weighted plane wave. -/
def b (j : Fin d) (x p : E d) : ℂ :=
  (p j : ℂ) * a x p

theorem continuous_a (x : E d) : Continuous (a x) := by
  unfold a
  fun_prop

theorem continuous_b (j : Fin d) (x : E d) : Continuous (b j x) := by
  have hj : Continuous (fun p : E d => p j) :=
    PiLp.continuous_apply 2 _ j
  exact (Complex.continuous_ofReal.comp hj).mul (continuous_a x)

@[simp] theorem norm_a (x p : E d) : ‖a x p‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem norm_b (j : Fin d) (x p : E d) :
    ‖b j x p‖ = ‖p j‖ := by
  rw [b, norm_mul, Complex.norm_real, norm_a, mul_one]

/-- The squared L² norm computed using a pointwise representative. -/
theorem norm_sq_toLp {μ : Measure (E d)} {f : E d → ℂ}
    (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with p hp
  rw [hp, real_inner_self_eq_norm_sq]

variable (μ : Measure (E d)) [IsFiniteMeasure μ]

theorem memLp_a (x : E d) : MemLp (a x) 2 μ :=
  MemLp.of_bound (continuous_a x).aestronglyMeasurable 1
    (ae_of_all _ fun p => (norm_a x p).le)

theorem memLp_b (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (j : Fin d) (x : E d) : MemLp (b j x) 2 μ := by
  refine MemLp.of_bound (continuous_b j x).aestronglyMeasurable 1 ?_
  filter_upwards [hμ] with p hp
  rw [norm_b]
  exact (PiLp.norm_apply_le p j).trans_eq hp

/-- The plane wave as a vector of the complex Hilbert space L²(μ). -/
def aLp (x : E d) : Lp ℂ 2 μ :=
  (memLp_a μ x).toLp (a x)

/-- The coordinate-weighted plane wave as a vector of L²(μ). -/
def bLp (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (j : Fin d) (x : E d) : Lp ℂ 2 μ :=
  (memLp_b μ hμ j x).toLp (b j x)

theorem coeFn_aLp (x : E d) :
    ⇑(aLp μ x) =ᵐ[μ] a x :=
  (memLp_a μ x).coeFn_toLp

theorem coeFn_bLp (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (j : Fin d) (x : E d) :
    ⇑(bLp μ hμ j x) =ᵐ[μ] b j x :=
  (memLp_b μ hμ j x).coeFn_toLp

theorem norm_sq_aLp (x : E d) :
    ‖aLp μ x‖ ^ 2 = μ.real univ := by
  rw [aLp, norm_sq_toLp]
  simp only [norm_a, one_pow, integral_const, smul_eq_mul, mul_one]

theorem norm_sq_bLp (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (j : Fin d) (x : E d) :
    ‖bLp μ hμ j x‖ ^ 2 = ∫ p : E d, ‖p j‖ ^ 2 ∂μ := by
  rw [bLp, norm_sq_toLp]
  simp only [norm_b]

theorem integrable_coordinate_sq (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (j : Fin d) :
    Integrable (fun p : E d => ‖p j‖ ^ 2) μ := by
  simpa only [norm_b] using (memLp_b μ hμ j 0).norm.integrable_sq

/-- The coordinate second moments sum to the mass of the sphere measure. -/
theorem sum_coordinate_sq (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) :
    (∑ j : Fin d, ∫ p : E d, ‖p j‖ ^ 2 ∂μ) = μ.real univ := by
  have hi (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun p : E d => ‖p j‖ ^ 2) μ :=
    integrable_coordinate_sq μ hμ j
  rw [← integral_finsetSum Finset.univ hi]
  calc
    _ = ∫ _p : E d, (1 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hμ] with p hp
      rw [← EuclideanSpace.norm_sq_eq p, hp, one_pow]
    _ = μ.real univ := by
      rw [integral_const, smul_eq_mul, mul_one]

theorem sum_norm_sq_bLp (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (x : E d) :
    (∑ j : Fin d, ‖bLp μ hμ j x‖ ^ 2) = μ.real univ := by
  simp_rw [norm_sq_bLp]
  exact sum_coordinate_sq μ hμ

variable {μ}
variable (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
variable (basis : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))

/-- Summability of the squared plane-wave coefficients. -/
theorem summable_a (x : E d) :
    Summable (fun i : ℕ => ‖inner ℂ (basis i) (aLp μ x)‖ ^ 2) :=
  basis.summable_norm_inner_sq (aLp μ x)

/-- Summability of the squared coefficients in each coordinate. -/
theorem summable_b (j : Fin d) (x : E d) :
    Summable (fun i : ℕ =>
      ‖inner ℂ (basis i) (bLp μ hμ j x)‖ ^ 2) :=
  basis.summable_norm_inner_sq (bLp μ hμ j x)

/-- Summability after adding all coordinate energies. -/
theorem summable_sum_b (x : E d) :
    Summable (fun i : ℕ =>
      ∑ j : Fin d, ‖inner ℂ (basis i) (bLp μ hμ j x)‖ ^ 2) :=
  summable_sum fun j _ => summable_b hμ basis j x

/-- Parseval for the plane wave. The energy is independent of `x`. -/
theorem tsum_a (x : E d) :
    (∑' i : ℕ, ‖inner ℂ (basis i) (aLp μ x)‖ ^ 2) =
      μ.real univ := by
  rw [basis.tsum_norm_inner_sq, norm_sq_aLp]

/-- Parseval in one coordinate gives its second moment under `μ`. -/
theorem tsum_b (j : Fin d) (x : E d) :
    (∑' i : ℕ, ‖inner ℂ (basis i) (bLp μ hμ j x)‖ ^ 2) =
      ∫ p : E d, ‖p j‖ ^ 2 ∂μ := by
  rw [basis.tsum_norm_inner_sq, norm_sq_bLp]

/-- The two Parseval energies in the plane-wave form of Section 2
are equal because the frequency measure is supported on the unit sphere. -/
theorem sum_tsum_b (x : E d) :
    (∑ j : Fin d, ∑' i : ℕ,
      ‖inner ℂ (basis i) (bLp μ hμ j x)‖ ^ 2) =
      μ.real univ := by
  simp_rw [basis.tsum_norm_inner_sq]
  exact sum_norm_sq_bLp μ hμ x

/-- Pointwise cancellation of the two energies before integration in `x`. -/
theorem parseval_difference_eq_zero (x : E d) :
    (∑' i : ℕ, ‖inner ℂ (basis i) (aLp μ x)‖ ^ 2) -
      (∑ j : Fin d, ∑' i : ℕ,
        ‖inner ℂ (basis i) (bLp μ hμ j x)‖ ^ 2) = 0 := by
  rw [tsum_a basis x, sum_tsum_b hμ basis x, sub_self]

end

end PlaneWave

end Gap
