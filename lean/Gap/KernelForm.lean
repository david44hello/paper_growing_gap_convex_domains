-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Testing
public import Gap.TraceDiagonal

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate

namespace Gap

noncomputable section

variable {d : ℕ} {μ : Measure (Space d)} [IsFiniteMeasure μ]

namespace PlaneWave

omit [IsFiniteMeasure μ] in
private theorem integrable_conjugate {g : Space d → ℂ} (hg : Integrable g μ) :
    Integrable (fun p => conj (g p)) μ :=
  hg.norm.mono' hg.aestronglyMeasurable.star
    (.of_forall fun p => (Complex.norm_conj (g p)).le)

private theorem integrable_density (f : Density μ) : Integrable (⇑f) μ :=
  (Lp.memLp f).integrable (by norm_num)

/-- The representative here is used only inside the integral. -/
theorem inner_aLp_eq_integral (f : Density μ) (x : Space d) :
    inner ℂ f (aLp μ x) = ∫ p, conj (f p) * a x p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_aLp μ x] with p hp
  rw [hp, RCLike.inner_apply']

theorem inner_bLp_eq_integral (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (f : Density μ) (j : Fin d) (x : Space d) :
    inner ℂ f (bLp μ hμ j x) = ∫ p, conj (f p) * b j x p ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_bLp μ hμ j x] with p hp
  rw [hp, RCLike.inner_apply']

omit [IsFiniteMeasure μ] in
private theorem norm_b_le_one (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (j : Fin d) (x : Space d) :
    ∀ᵐ p ∂μ, ‖b j x p‖ ≤ 1 := by
  filter_upwards [hμ] with p hp
  rw [norm_b]
  exact (PiLp.norm_apply_le p j).trans_eq hp

/-- Finite mass puts the density in L¹. The same majorant works for every
spatial point, even when the wave bound holds only almost everywhere. -/
private theorem continuous_coeff (f : Density μ) (w : Space d → Space d → ℂ)
    (hw : ∀ x, Continuous (w x)) (hc : ∀ p, Continuous fun x => w x p)
    (hb : ∀ x, ∀ᵐ p ∂μ, ‖w x p‖ ≤ 1) :
    Continuous fun x => ∫ p, conj (f p) * w x p ∂μ := by
  have hf := integrable_density f
  refine continuous_of_dominated (bound := fun p => ‖f p‖) ?_ ?_ hf.norm ?_
  · exact fun x => (integrable_conjugate hf).aestronglyMeasurable.mul
      (hw x).aestronglyMeasurable
  · intro x
    filter_upwards [hb x] with p hp
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) hp
  · exact .of_forall fun p => continuous_const.mul (hc p)

/-- The unweighted coefficient needs no support hypothesis. -/
theorem continuous_inner_aLp (f : Density μ) :
    Continuous fun x => inner ℂ f (aLp μ x) := by
  simp_rw [inner_aLp_eq_integral]
  exact continuous_coeff f a continuous_a (fun p => by unfold a; fun_prop)
    (fun x => .of_forall fun p => (norm_a x p).le)

/-- Sphere support bounds the coordinate multiplier by one. -/
theorem continuous_inner_bLp (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) (j : Fin d) :
    Continuous fun x => inner ℂ f (bLp μ hμ j x) := by
  simp_rw [inner_bLp_eq_integral]
  exact continuous_coeff f (b j) (continuous_b j) (fun p => by unfold b a; fun_prop)
    (norm_b_le_one hμ j)

theorem continuous_inner_aLp_neg (f : Density μ) :
    Continuous fun x => inner ℂ f (aLp μ (-x)) :=
  (continuous_inner_aLp f).comp continuous_neg

theorem continuous_inner_bLp_neg (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) (j : Fin d) :
    Continuous fun x => inner ℂ f (bLp μ hμ j (-x)) :=
  (continuous_inner_bLp hμ f j).comp continuous_neg

theorem measurable_inner_aLp_neg (f : Density μ) :
    Measurable fun x => inner ℂ f (aLp μ (-x)) :=
  (continuous_inner_aLp_neg f).measurable

theorem measurable_inner_bLp_neg (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) (j : Fin d) :
    Measurable fun x => inner ℂ f (bLp μ hμ j (-x)) :=
  (continuous_inner_bLp_neg hμ f j).measurable

/-- A rank-one product on the two independent copies of frequency space. -/
private def rankOne (g : Space d → ℂ) (pq : Space d × Space d) : ℂ :=
  g pq.1 * conj (g pq.2)

private theorem integrable_rankOne (f : Density μ) {w : Space d → ℂ}
    (hw : Continuous w) (hb : ∀ᵐ p ∂μ, ‖w p‖ ≤ 1) :
    Integrable (rankOne fun p => conj (f p) * w p) (μ.prod μ) := by
  have hg := (integrable_conjugate (integrable_density f)).mul_bdd hw.aestronglyMeasurable hb
  exact hg.mul_prod (integrable_conjugate hg)

private theorem integral_rankOne (g : Space d → ℂ) :
    (∫ pq, rankOne g pq ∂μ.prod μ) = ((‖∫ p, g p ∂μ‖ ^ 2 : ℝ) : ℂ) := by
  unfold rankOne
  rw [integral_prod_mul g (fun p => conj (g p)), integral_conj, Complex.mul_conj',
    Complex.ofReal_pow]

/-- The frequency factor is independent of the integration variable in U. -/
private def amplitude (f : Density μ) (pq : Space d × Space d) : ℂ :=
  (conj (f pq.1) * f pq.2) * ((1 - ⟪pq.1, pq.2⟫ : ℝ) : ℂ)

private def integrand (f : Density μ) (pq : Space d × Space d) (x : Space d) : ℂ :=
  amplitude f pq * a x (pq.2 - pq.1)

/-- Conjugating the second factor reverses its phase. -/
private theorem phase (x p q : Space d) :
    a x (q - p) = a (-x) p * conj (a (-x) q) := by
  unfold a
  rw [inner_sub_left, inner_neg_right, inner_neg_right, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem inner_coords (p q : Space d) :
    (⟪p, q⟫ : ℂ) = ∑ j, (p j : ℂ) * (q j : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  simp only [Real.inner_apply, Complex.ofReal_mul]

omit [IsFiniteMeasure μ] in
/-- Algebraic identity valid for all frequencies, before imposing sphere support. -/
private theorem split_integrand (f : Density μ) (x : Space d) (pq : Space d × Space d) :
    integrand f pq x =
      rankOne (fun p => conj (f p) * a (-x) p) pq -
        ∑ j, rankOne (fun p => conj (f p) * b j (-x) p) pq := by
  have hcoord (j : Fin d) :
      rankOne (fun p => conj (f p) * b j (-x) p) pq =
        ((pq.1 j : ℂ) * (pq.2 j : ℂ)) * rankOne (fun p => conj (f p) * a (-x) p) pq := by
    simp only [rankOne, b, map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hcoord]
  rw [← Finset.sum_mul, ← inner_coords, integrand, amplitude, phase, Complex.ofReal_sub,
    Complex.ofReal_one, rankOne, map_mul, starRingEnd_self_apply]
  ring

private theorem integral_integrand (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) (x : Space d) :
    (∫ pq, integrand f pq x ∂μ.prod μ) =
      ((‖inner ℂ f (aLp μ (-x))‖ ^ 2 -
        ∑ j, ‖inner ℂ f (bLp μ hμ j (-x))‖ ^ 2 : ℝ) : ℂ) := by
  have ha := integrable_rankOne f (continuous_a (-x))
    (.of_forall fun p => (norm_a (-x) p).le)
  have hb (j : Fin d) (_ : j ∈ Finset.univ) :=
    integrable_rankOne f (continuous_b j (-x)) (norm_b_le_one hμ j (-x))
  simp_rw [split_integrand]
  rw [integral_sub ha (integrable_finsetSum _ hb), integral_finsetSum _ hb,
    Complex.ofReal_sub, Complex.ofReal_sum]
  simp_rw [integral_rankOne, inner_aLp_eq_integral, inner_bLp_eq_integral]

/-- On the two independent sphere copies, Cauchy–Schwarz bounds the multiplier
by two. The remaining majorant factors into two L¹ functions. -/
private theorem integrable_amplitude (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    Integrable (amplitude f) (μ.prod μ) := by
  have hf := integrable_density f
  unfold amplitude
  refine ((integrable_conjugate hf).mul_prod hf).mul_bdd (c := 2) ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · have hp : ∀ᵐ pq ∂μ.prod μ, ‖pq.1‖ = 1 := Measure.quasiMeasurePreserving_fst.ae hμ
    have hq : ∀ᵐ pq ∂μ.prod μ, ‖pq.2‖ = 1 := Measure.quasiMeasurePreserving_snd.ae hμ
    filter_upwards [hp, hq] with pq hpq hqp
    rw [Complex.norm_real]
    calc
      _ ≤ ‖(1 : ℝ)‖ + ‖⟪pq.1, pq.2⟫‖ := norm_sub_le _ _
      _ ≤ ‖(1 : ℝ)‖ + ‖pq.1‖ * ‖pq.2‖ :=
        add_le_add_right (norm_inner_le_norm _ _) _
      _ = 2 := by norm_num [hpq, hqp]

/-- The only spatial input to Fubini is finite mass. -/
private theorem integrable_integrand (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    Integrable (Function.uncurry (integrand f)) ((μ.prod μ).prod ν) := by
  unfold Function.uncurry integrand
  refine ((integrable_amplitude hμ f).comp_fst ν).mul_bdd (c := 1) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold a
    fun_prop
  · exact .of_forall fun z => (norm_a z.2 (z.1.2 - z.1.1)).le

omit [IsFiniteMeasure μ] in
private theorem integral_spatial (U : Set (Space d)) (f : Density μ) (p q : Space d) :
    (∫ x in U, integrand f (p, q) x) = star (f p) * kernel U p q * f q := by
  simp only [integrand, integral_const_mul, amplitude, a, kernel, indicatorTransform,
    Complex.star_def]
  ring

end PlaneWave

open PlaneWave

variable {U : Set (Space d)}

/-- Absolute integrability on frequency pairs for the iterated integral in
`quadratic`. This also applies to restrictions of the sphere measure. -/
theorem integrable_quadratic_kernel (hU : volume U ≠ ⊤)
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    Integrable (fun pq : Space d × Space d =>
      star (f pq.1) * kernel U pq.1 pq.2 * f pq.2) (μ.prod μ) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hi := (integrable_integrand (volume.restrict U) hμ f).integral_prod_left
  apply hi.congr
  exact .of_forall fun pq => integral_spatial U f pq.1 pq.2

/-- The energy difference is integrable even if the finite-volume set is unbounded. -/
theorem integrableOn_planeWave_form (hU : volume U ≠ ⊤)
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    IntegrableOn (fun x =>
      ‖inner ℂ f (aLp μ (-x))‖ ^ 2 -
        ∑ j : Fin d, ‖inner ℂ f (bLp μ hμ j (-x))‖ ^ 2) U := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hi := (integrable_integrand (volume.restrict U) hμ f).integral_prod_right
  apply hi.re.congr
  refine .of_forall fun x => ?_
  exact congrArg Complex.re (integral_integrand hμ f x)

private theorem quadratic_swap (hU : volume U ≠ ⊤) (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (f : Density μ) :
    quadratic U μ f = ∫ x in U, ∫ pq, integrand f pq x ∂μ.prod μ := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hi := integrable_integrand (volume.restrict U) hμ f
  rw [quadratic, ← integral_prod _ (integrable_quadratic_kernel hU hμ f),
    ← integral_integral_swap hi]
  apply integral_congr_ae
  exact .of_forall fun pq => (integral_spatial U f pq.1 pq.2).symm

/-- Section 2, including the vanishing imaginary part. Finite volume suffices.
The sign of the spatial argument matches the positive phase at q − p. -/
theorem quadratic_eq_integral_planeWave (hU : volume U ≠ ⊤)
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    quadratic U μ f = ((∫ x in U,
      ‖inner ℂ f (aLp μ (-x))‖ ^ 2 -
        ∑ j : Fin d, ‖inner ℂ f (bLp μ hμ j (-x))‖ ^ 2 : ℝ) : ℂ) := by
  rw [quadratic_swap hU hμ f]
  simp_rw [integral_integrand hμ f]
  exact integral_ofReal

/-- The real sphere form on any bounded set, in particular any bounded open set. -/
theorem quadratic_re_eq_integral (hU : Bornology.IsBounded U)
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1) (f : Density μ) :
    (quadratic U μ f).re = ∫ x in U,
      ‖inner ℂ f (aLp μ (-x))‖ ^ 2 -
        ∑ j : Fin d, ‖inner ℂ f (bLp μ hμ j (-x))‖ ^ 2 := by
  rw [quadratic_eq_integral_planeWave hU.measure_lt_top.ne hμ f, Complex.ofReal_re]

end

end Gap
