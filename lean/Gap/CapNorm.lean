-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Waves

/-!
# Transverse Plancherel for graph caps

Version 1.0. The chart supplies the surface element `ω y dy` and the graph height
`h y`. Only finiteness of the projected volume is needed from boundedness. The
extension uses angular frequency, so `Waves.coeff_energy` supplies the factor
`(2 * π) ^ m`. No restriction on the sign of the height is needed.

* `capExtension_sq_le` gives the estimate directly on a bounded domain.
* `CapChart.slab_bound` and `CapChart.surface_bound` retain the product L²
  statement for unweighted and surface L² input, respectively.
* `CapSlabBound.add` combines charts and `CapSlabBound.on_subset` restricts
  the result to the set in the slab.
* `capExtension_add_lineDeriv_bound` estimates derivatives of the sum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real
open scoped RealInnerProductSpace

namespace Gap

open Waves (E)

variable {m : ℕ} {D : Set (E m)} {h ω : E m → ℝ} {M H : ℝ} {f : E m → ℂ}

/-- Data from one graph chart. The bounds on the density only concern the chart.
The input function and the slab width are independent of these geometric data. -/
structure CapChart (D : Set (E m)) (h ω : E m → ℝ) (M : ℝ) : Prop where
  domain : MeasurableSet D
  finite : volume D < ⊤
  height : Measurable h
  weight : Measurable ω
  bounds : ∀ y ∈ D, 0 ≤ ω y ∧ ω y ≤ M

/-- The positive-sign plane wave at transverse position `x` and height `t`. -/
def capPhase (h : E m → ℝ) (x : E m) (t : ℝ) (y : E m) : ℂ :=
  Complex.exp ((↑(⟪x, y⟫ + t * h y) : ℂ) * Complex.I)

@[simp] theorem norm_capPhase (h : E m → ℝ) (x : E m) (t : ℝ) (y : E m) :
    ‖capPhase h x t y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Extension from the graph `y ↦ (y, h y)` with surface element `ω y dy`. -/
def capExtension (D : Set (E m)) (h ω : E m → ℝ) (f : E m → ℂ) (x : E m) (t : ℝ) : ℂ :=
  ∫ y in D, capPhase h x t y * ((ω y : ℂ) * f y)

namespace CapChart

variable (c : CapChart D h ω M) (hf : MemLp f 2 (volume.restrict D))

include c hf

/-- At every observation point the phase has modulus one and the density is
bounded on the chart. The input L² hypothesis is for unweighted chart volume. -/
theorem integrand_memLp (x : E m) (t : ℝ) :
    MemLp (fun y => capPhase h x t y * ((ω y : ℂ) * f y)) 2 (volume.restrict D) := by
  have hh := c.height
  have hw := c.weight
  have hp : Measurable (capPhase h x t) := by unfold capPhase; fun_prop
  have hw' : Measurable (fun y => (ω y : ℂ)) := by fun_prop
  refine hf.of_le_mul (c := M) (hp.aestronglyMeasurable.mul
    (hw'.aestronglyMeasurable.mul hf.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem c.domain] with y hy
  rw [norm_mul, norm_capPhase, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (c.bounds y hy).1]
  exact mul_le_mul_of_nonneg_right (c.bounds y hy).2 (norm_nonneg _)

/-- Finite projected volume gives absolute convergence at every observation point. -/
theorem integrand_integrable (x : E m) (t : ℝ) :
    IntegrableOn (fun y => capPhase h x t y * ((ω y : ℂ) * f y)) D := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr c.finite.ne
  exact (c.integrand_memLp hf x t).integrable (by norm_num)

/-- Surface L² energy is finite, even if the density vanishes on part of the chart. -/
theorem input_integrable : IntegrableOn (fun y => ω y * ‖f y‖ ^ 2) D := by
  refine ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).bdd_mul
    (c := M) c.weight.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem c.domain] with y hy
  rw [Real.norm_of_nonneg (c.bounds y hy).1]
  exact (c.bounds y hy).2

/-- The vertical phase has modulus one. Plancherel thus gives the same exact
transverse energy at every height, with the *square* of the density. -/
theorem slice_energy (t : ℝ) :
    Integrable (fun x => ‖capExtension D h ω f x t‖ ^ 2) ∧
    (∫ x, ‖capExtension D h ω f x t‖ ^ 2) =
      (2 * π) ^ m * ∫ y in D, ω y ^ 2 * ‖f y‖ ^ 2 := by
  let g := fun y => capPhase h 0 t y * ((ω y : ℂ) * f y)
  have hg : MemLp g 2 (volume.restrict D) := c.integrand_memLp hf 0 t
  let u := hg.toLp g
  have hu : (fun y => u y) =ᵐ[volume.restrict D] g := hg.coeFn_toLp
  have he (x : E m) : capExtension D h ω f x t = Waves.coeff u (-x) := by
    unfold capExtension Waves.coeff
    apply integral_congr_ae
    filter_upwards [hu] with y hy
    rw [hy, inner_neg_right, neg_neg, real_inner_comm x y]
    simp only [g, capPhase, inner_zero_left, zero_add, Complex.ofReal_add,
      add_mul, Complex.exp_add, mul_assoc]
  have hnorm : ‖u‖ ^ 2 = ∫ y in D, ω y ^ 2 * ‖f y‖ ^ 2 := by
    calc
      _ = ∫ y in D, ‖u y‖ ^ 2 := by
        have hinner := L2.inner_def (𝕜 := ℂ) u u
        simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at hinner
        exact RCLike.ofReal_injective hinner
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hu] with y hy
        simp [hy, g, mul_pow, Complex.norm_real]
  obtain ⟨hi, hpl⟩ := Waves.coeff_energy c.domain c.finite u
  simp_rw [he]
  refine ⟨hi.comp_neg, ?_⟩
  rw [integral_neg_eq_self (fun x => ‖Waves.coeff u x‖ ^ 2), hpl, hnorm]

theorem weight_sq_integrable : IntegrableOn (fun y => ω y ^ 2 * ‖f y‖ ^ 2) D := by
  refine ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).bdd_mul
    (c := M ^ 2) (c.weight.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem c.domain] with y hy
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (c.bounds y hy).1 (c.bounds y hy).2 2

/-- The conversion from transverse energy to surface energy costs one power of
the upper bound since `ω² ≤ M * ω` on the chart. -/
theorem weight_sq_le :
    (∫ y in D, ω y ^ 2 * ‖f y‖ ^ 2) ≤ M * ∫ y in D, ω y * ‖f y‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_ae (c.weight_sq_integrable hf) ((c.input_integrable hf).const_mul M) ?_
  filter_upwards [ae_restrict_mem c.domain] with y hy
  rw [sq (ω y), mul_assoc]
  exact mul_le_mul_of_nonneg_right (c.bounds y hy).2
    (mul_nonneg (c.bounds y hy).1 (sq_nonneg _))

/-- Uniform bound on each transverse plane. -/
theorem slice_sq_le (t : ℝ) :
    (∫ x, ‖capExtension D h ω f x t‖ ^ 2) ≤
      (2 * π) ^ m * M * ∫ y in D, ω y * ‖f y‖ ^ 2 := by
  rw [(c.slice_energy hf t).2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (c.weight_sq_le hf) (by positivity)

/-- The outer integral is the integral of a constant over a finite interval. -/
theorem slab_energy (hH : 0 ≤ H) :
    (∫ t in Ioo 0 H, ∫ x, ‖capExtension D h ω f x t‖ ^ 2) =
      H * (2 * π) ^ m * ∫ y in D, ω y ^ 2 * ‖f y‖ ^ 2 := by
  simp_rw [fun t => (c.slice_energy hf t).2]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hH, sub_zero, smul_eq_mul, mul_assoc]

theorem slab_sq_le (hH : 0 ≤ H) :
    (∫ t in Ioo 0 H, ∫ x, ‖capExtension D h ω f x t‖ ^ 2) ≤
      H * (2 * π) ^ m * M * ∫ y in D, ω y * ‖f y‖ ^ 2 := by
  rw [c.slab_energy hf hH, mul_assoc (H * (2 * π) ^ m)]
  exact mul_le_mul_of_nonneg_left (c.weight_sq_le hf) (by positivity)

/-- Continuity in both observation variables follows by domination by the
absolute value of the integrand at the origin. -/
theorem continuous :
    Continuous (fun z : E m × ℝ => capExtension D h ω f z.1 z.2) := by
  refine continuous_of_dominated
    (F := fun (z : E m × ℝ) y => capPhase h z.1 z.2 y * ((ω y : ℂ) * f y))
    (μ := volume.restrict D) (fun z => (c.integrand_memLp hf z.1 z.2).aestronglyMeasurable)
    ?_ (c.integrand_integrable hf 0 0).norm ?_
  · intro z
    filter_upwards with y
    simp
  · filter_upwards with y
    unfold capPhase
    fun_prop

/-- Joint L² membership on the product slab. For each height the inner integral
is finite by Plancherel and its value is independent of the height. -/
theorem slab_memLp (H : ℝ) :
    MemLp (fun z : E m × ℝ => capExtension D h ω f z.1 z.2) 2
      (volume.prod (volume.restrict (Ioo 0 H))) := by
  refine (memLp_two_iff_integrable_sq_norm (c.continuous hf).aestronglyMeasurable).mpr ?_
  refine (integrable_prod_iff' ((c.continuous hf).norm.pow 2).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun t => (c.slice_energy hf t).1), ?_⟩
  change IntegrableOn (fun t => ∫ x, ‖‖capExtension D h ω f x t‖ ^ 2‖) (Ioo 0 H)
  simp_rw [Real.norm_of_nonneg (sq_nonneg _), fun t => (c.slice_energy hf t).2]
  exact integrableOn_const (by finiteness)

end CapChart

/-- Cap estimate for a bounded measurable projected domain. The result also
holds in dimension zero, so no lower bound on the transverse dimension is needed. -/
theorem capExtension_sq_le (hD : MeasurableSet D) (hb : Bornology.IsBounded D)
    (hh : Measurable h) (hw : Measurable ω) (hwM : ∀ y ∈ D, 0 ≤ ω y ∧ ω y ≤ M)
    (hf : MemLp f 2 (volume.restrict D)) (hH : 0 ≤ H) :
    (∫ t in Ioo 0 H, ∫ x, ‖capExtension D h ω f x t‖ ^ 2) ≤
      H * (2 * π) ^ m * M * ∫ y in D, ω y * ‖f y‖ ^ 2 :=
  (CapChart.mk hD hb.measure_lt_top hh hw hwM).slab_sq_le hf hH

/-- A bound for a field on the whole slab, retaining joint L² membership for
Fubini and restriction to the physical domain. The spatial variable comes first. -/
structure CapSlabBound (F : E m × ℝ → ℂ) (H B : ℝ) : Prop where
  memLp : MemLp F 2 (volume.prod (volume.restrict (Ioo 0 H)))
  le : (∫ t in Ioo 0 H, ∫ x, ‖F (x, t)‖ ^ 2) ≤ B

namespace CapSlabBound

variable {F G : E m × ℝ → ℂ} {B C : ℝ}

theorem integrable (b : CapSlabBound F H B) :
    Integrable (fun z => ‖F z‖ ^ 2) (volume.prod (volume.restrict (Ioo 0 H))) :=
  (memLp_two_iff_integrable_sq_norm b.memLp.aestronglyMeasurable).mp b.memLp

/-- The physical domain may occupy any subset of the slab. -/
theorem on_subset (b : CapSlabBound F H B) {U : Set (E m × ℝ)}
    (hU : U ⊆ univ ×ˢ Ioo 0 H) :
    IntegrableOn (fun z => ‖F z‖ ^ 2) U ∧ (∫ z in U, ‖F z‖ ^ 2) ≤ B := by
  have hμ : (volume : Measure (E m × ℝ)).restrict (univ ×ˢ Ioo 0 H) =
      volume.prod (volume.restrict (Ioo 0 H)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hi : IntegrableOn (fun z => ‖F z‖ ^ 2) (univ ×ˢ Ioo 0 H) := by
    rw [IntegrableOn, hμ]
    exact b.integrable
  refine ⟨hi.mono_set hU, (setIntegral_mono_set hi
    (ae_of_all _ fun z => sq_nonneg _) (ae_of_all _ hU)).trans ?_⟩
  rw [hμ, integral_prod_symm _ b.integrable]
  exact b.le

/-- Cross terms between the two hemispheres need no orthogonality assumption. -/
theorem add (b : CapSlabBound F H B) (b' : CapSlabBound G H C) :
    CapSlabBound (fun z => F z + G z) H (2 * (B + C)) := by
  have hsum := b.memLp.add b'.memLp
  have hi := (memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).mp hsum
  let μ : Measure (E m × ℝ) := volume.prod (volume.restrict (Ioo 0 H))
  refine ⟨hsum, ?_⟩
  calc
    _ = ∫ z, ‖(F + G) z‖ ^ 2 ∂μ := (integral_prod_symm _ hi).symm
    _ ≤ ∫ z, 2 * (‖F z‖ ^ 2 + ‖G z‖ ^ 2) ∂μ := by
      refine integral_mono hi ((b.integrable.add b'.integrable).const_mul 2) ?_
      intro z
      change ‖F z + G z‖ ^ 2 ≤ 2 * (‖F z‖ ^ 2 + ‖G z‖ ^ 2)
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by nlinarith [sq_nonneg (‖F z‖ - ‖G z‖)])
    _ ≤ _ := by
      unfold μ
      rw [integral_const_mul, integral_add b.integrable b'.integrable,
        integral_prod_symm _ b.integrable, integral_prod_symm _ b'.integrable]
      exact mul_le_mul_of_nonneg_left (add_le_add b.le b'.le) (by norm_num)

end CapSlabBound

theorem CapChart.slab_bound (c : CapChart D h ω M) (hf : MemLp f 2 (volume.restrict D))
    (hH : 0 ≤ H) :
    CapSlabBound (fun z : E m × ℝ => capExtension D h ω f z.1 z.2) H
      (H * (2 * π) ^ m * M * ∫ y in D, ω y * ‖f y‖ ^ 2) :=
  ⟨c.slab_memLp hf H, c.slab_sq_le hf hH⟩

variable {D' : Set (E m)} {h' ω' : E m → ℝ} {f' : E m → ℂ}

/-- Two charts with a common density bound, allowing different projections,
heights, weights and inputs. The projections may overlap. -/
theorem capExtension_add_sq_le (c : CapChart D h ω M) (c' : CapChart D' h' ω' M)
    (hf : MemLp f 2 (volume.restrict D)) (hf' : MemLp f' 2 (volume.restrict D'))
    (hH : 0 ≤ H) :
    (∫ t in Ioo 0 H, ∫ x, ‖capExtension D h ω f x t + capExtension D' h' ω' f' x t‖ ^ 2) ≤
      2 * (H * (2 * π) ^ m * M) *
        ((∫ y in D, ω y * ‖f y‖ ^ 2) + ∫ y in D', ω' y * ‖f' y‖ ^ 2) := by
  rw [mul_assoc 2, mul_add (H * (2 * π) ^ m * M)]
  exact ((c.slab_bound hf hH).add (c'.slab_bound hf' hH)).le

/-! ## Surface measure input -/

/-- The pullback of surface measure in the given chart. Identifying this
measure with a geometric surface measure is the chart parametrization input. -/
def capMeasure (D : Set (E m)) (ω : E m → ℝ) : Measure (E m) :=
  (volume.restrict D).withDensity (fun y => ENNReal.ofReal (ω y))

theorem CapChart.integral_capMeasure (c : CapChart D h ω M) (g : E m → ℝ) :
    (∫ y, g y ∂capMeasure D ω) = ∫ y in D, ω y * g y := by
  unfold capMeasure
  rw [integral_withDensity_eq_integral_toReal_smul c.weight.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem c.domain] with y hy
  rw [ENNReal.toReal_ofReal (c.bounds y hy).1, smul_eq_mul]

/-- Surface L² alone suffices. In particular `f` can be arbitrary where `ω`
vanishes. Absorb the entire density into the input to a flat measure chart. -/
theorem CapChart.surface_bound (c : CapChart D h ω M) (hf : MemLp f 2 (capMeasure D ω))
    (hH : 0 ≤ H) :
    CapSlabBound (fun z : E m × ℝ => capExtension D h ω f z.1 z.2) H
      (H * (2 * π) ^ m * M * ∫ y, ‖f y‖ ^ 2 ∂capMeasure D ω) := by
  let g := fun y => (ω y : ℂ) * f y
  have hm : AEStronglyMeasurable g (volume.restrict D) := by
    refine ((aestronglyMeasurable_withDensity_iff c.weight.real_toNNReal).mp
      hf.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem c.domain] with y hy
    rw [Real.coe_toNNReal _ (c.bounds y hy).1, Algebra.smul_def]
    rfl
  have hi : IntegrableOn (fun y => ω y * ‖f y‖ ^ 2) D := by
    refine ((integrable_withDensity_iff_integrable_coe_smul c.weight.real_toNNReal).mp
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)).congr ?_
    filter_upwards [ae_restrict_mem c.domain] with y hy
    rw [Real.coe_toNNReal _ (c.bounds y hy).1, smul_eq_mul]
  have hgi : IntegrableOn (fun y => ‖g y‖ ^ 2) D := by
    have hw : ∀ᵐ y ∂volume.restrict D, ‖ω y‖ ≤ M := by
      filter_upwards [ae_restrict_mem c.domain] with y hy
      rw [Real.norm_of_nonneg (c.bounds y hy).1]
      exact (c.bounds y hy).2
    refine (hi.bdd_mul c.weight.aestronglyMeasurable hw).congr ?_
    filter_upwards with y
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← mul_assoc]
    rw [sq (ω y)]
  have hg := (memLp_two_iff_integrable_sq_norm hm).mpr hgi
  have c₁ : CapChart D h (fun _ => 1) 1 :=
    ⟨c.domain, c.finite, c.height, measurable_const, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have b := c₁.slab_bound hg hH
  simp only [capExtension, Complex.ofReal_one, one_mul, mul_one] at b
  refine ⟨b.memLp, b.le.trans ?_⟩
  rw [c.integral_capMeasure, mul_assoc (H * (2 * π) ^ m), ← integral_const_mul M]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hgi (hi.const_mul M) ?_) (by positivity)
  filter_upwards [ae_restrict_mem c.domain] with y hy
  dsimp [g]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (c.bounds y hy).1, mul_pow,
    sq (ω y), mul_assoc]
  exact mul_le_mul_of_nonneg_right (c.bounds y hy).2 (mul_nonneg (c.bounds y hy).1 (sq_nonneg _))

/-! ## Multipliers and differentiation -/

namespace CapChart

variable (c : CapChart D h ω M) (hf : MemLp f 2 (volume.restrict D))
  {a : E m → ℂ}

include c hf

theorem mul_memLp (ha : Measurable a) (ha1 : ∀ y ∈ D, ‖a y‖ ≤ 1) :
    MemLp (fun y => a y * f y) 2 (volume.restrict D) := by
  refine hf.of_le (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem c.domain] with y hy
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha1 y hy)

/-- A contractive multiplier preserves the slab estimate with the *original*
input energy. Compare exact energies first to avoid any loss of constants. -/
theorem mul_slab_bound (ha : Measurable a) (ha1 : ∀ y ∈ D, ‖a y‖ ≤ 1) (hH : 0 ≤ H) :
    CapSlabBound (fun z : E m × ℝ => capExtension D h ω (fun y => a y * f y) z.1 z.2) H
      (H * (2 * π) ^ m * M * ∫ y in D, ω y * ‖f y‖ ^ 2) := by
  have hg := c.mul_memLp hf ha ha1
  refine ⟨c.slab_memLp hg H, le_trans ?_ (c.slab_sq_le hf hH)⟩
  rw [c.slab_energy hg hH, c.slab_energy hf hH]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (c.weight_sq_integrable hg)
    (c.weight_sq_integrable hf) ?_) (by positivity)
  filter_upwards [ae_restrict_mem c.domain] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) (ha1 y hy)) 2) (sq_nonneg _)

end CapChart

/-- The Fourier multiplier for differentiation in direction `v`. The tangential
and normal coordinate directions give `i yⱼ` and `i h(y)`, respectively. -/
def capSymbol (h : E m → ℝ) (v : E m × ℝ) (y : E m) : ℂ :=
  (↑(⟪v.1, y⟫ + v.2 * h y) : ℂ) * Complex.I

theorem measurable_capSymbol (hh : Measurable h) (v : E m × ℝ) :
    Measurable (capSymbol h v) := by
  unfold capSymbol
  fun_prop

private theorem hasDerivAt_capIntegrand (h ω : E m → ℝ) (f : E m → ℂ)
    (z v : E m × ℝ) (y : E m) (s : ℝ) :
    HasDerivAt (fun r : ℝ => capPhase h (z + r • v).1 (z + r • v).2 y * ((ω y : ℂ) * f y))
      (capPhase h (z + s • v).1 (z + s • v).2 y * ((ω y : ℂ) * (capSymbol h v y * f y))) s := by
  have hp : HasDerivAt (fun r : ℝ => ⟪(z + r • v).1, y⟫ + (z + r • v).2 * h y)
      (⟪v.1, y⟫ + v.2 * h y) s := by
    change HasDerivAt (fun r : ℝ => ⟪z.1 + r • v.1, y⟫ + (z.2 + r * v.2) * h y) _ s
    simp_rw [inner_add_left, real_inner_smul_left]
    simpa only [one_mul] using! (((hasDerivAt_id' s).mul_const ⟪v.1, y⟫).const_add ⟪z.1, y⟫).add
      ((((hasDerivAt_id' s).mul_const v.2).const_add z.2).mul_const (h y))
  simpa only [capPhase, capSymbol, mul_assoc, mul_left_comm, mul_comm] using
    (hp.ofReal_comp.mul_const Complex.I).cexp.mul_const ((ω y : ℂ) * f y)

namespace CapChart

variable (c : CapChart D h ω M) (hf : MemLp f 2 (volume.restrict D))
  {v : E m × ℝ}

include c hf

/-- Differentiate the actual extension along a line by dominated convergence.
The derivative integrand at any point has the same modulus as at the origin. -/
theorem hasLineDerivAt (hv : ∀ y ∈ D, ‖capSymbol h v y‖ ≤ 1) (z : E m × ℝ) :
    HasLineDerivAt ℝ (fun w : E m × ℝ => capExtension D h ω f w.1 w.2)
      (capExtension D h ω (fun y => capSymbol h v y * f y) z.1 z.2) z v := by
  let g := fun y => capSymbol h v y * f y
  have hg : MemLp g 2 (volume.restrict D) :=
    c.mul_memLp hf (measurable_capSymbol c.height v) hv
  let K := fun (a : E m → ℂ) (r : ℝ) y =>
    capPhase h (z + r • v).1 (z + r • v).2 y * ((ω y : ℂ) * a y)
  have hK (r : ℝ) : IntegrableOn (K f r) D := c.integrand_integrable hf _ _
  have hK' (r : ℝ) : IntegrableOn (K g r) D := c.integrand_integrable hg _ _
  have hb : ∀ᵐ y ∂volume.restrict D, ∀ r ∈ (univ : Set ℝ), ‖K g r y‖ ≤ ‖K g 0 y‖ := by
    filter_upwards with y
    intro r _
    simp [K]
  have hd : ∀ᵐ y ∂volume.restrict D, ∀ r ∈ (univ : Set ℝ),
      HasDerivAt (fun s => K f s y) (K g r y) r :=
    ae_of_all _ fun y r _ => hasDerivAt_capIntegrand h ω f z v y r
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := K f) (F' := K g) (x₀ := (0 : ℝ)) (μ := volume.restrict D)
    Filter.univ_mem (Filter.Eventually.of_forall fun r => (hK r).aestronglyMeasurable)
    (hK 0) (hK' 0).aestronglyMeasurable hb (hK' 0).norm hd
  simpa only [HasLineDerivAt, capExtension, K, g, zero_smul, add_zero] using key.2

/-- The same bound as for the undifferentiated field, for an actual directional
derivative with symbol bounded by one. -/
theorem lineDeriv_bound (hv : ∀ y ∈ D, ‖capSymbol h v y‖ ≤ 1) (hH : 0 ≤ H) :
    CapSlabBound (fun z => lineDeriv ℝ
      (fun w : E m × ℝ => capExtension D h ω f w.1 w.2) z v) H
      (H * (2 * π) ^ m * M * ∫ y in D, ω y * ‖f y‖ ^ 2) := by
  simp_rw [fun z => (c.hasLineDerivAt hf hv z).lineDeriv]
  exact c.mul_slab_bound hf (measurable_capSymbol c.height v) hv hH

end CapChart

/-- The Euclidean unit-ball condition is written as a sum of squares because
the default norm on the product of two normed spaces is the maximum norm. -/
theorem norm_capSymbol_le_one {v : E m × ℝ} {y : E m}
    (hv : ‖v.1‖ ^ 2 + v.2 ^ 2 ≤ 1) (hy : ‖y‖ ^ 2 + h y ^ 2 ≤ 1) :
    ‖capSymbol h v y‖ ≤ 1 := by
  rw [capSymbol, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |⟪v.1, y⟫| + |v.2 * h y| := abs_add_le _ _
    _ ≤ ‖v.1‖ * ‖y‖ + |v.2| * |h y| := by
      rw [abs_mul]
      exact add_le_add_left (abs_real_inner_le_norm _ _) _
    _ ≤ 1 := by
      have hsq := sq_nonneg (|v.2| - |h y|)
      rw [sub_sq, sq_abs, sq_abs] at hsq
      nlinarith [sq_nonneg (‖v.1‖ - ‖y‖)]

/-- A cap separated from the equator by `τ / 4` has the density bound used
in the slab argument. The hemisphere area formula supplies `1 / |h y|`.
The graph condition implies finite projected volume. -/
theorem CapChart.of_hemisphere {τ : ℝ} (hτ : 0 < τ) (hD : MeasurableSet D)
    (hh : Measurable h) (hsphere : ∀ y ∈ D, ‖y‖ ^ 2 + h y ^ 2 = 1)
    (hsep : ∀ y ∈ D, τ / 4 ≤ |h y|) :
    CapChart D h (fun y => 1 / |h y|) (4 / τ) := by
  have hsub : D ⊆ Metric.closedBall 0 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [hsphere y hy, sq_nonneg (h y)]
  refine ⟨hD, (measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top,
    hh, by fun_prop, ?_⟩
  intro y hy
  have hpos : 0 < |h y| := lt_of_lt_of_le (by positivity : 0 < τ / 4) (hsep y hy)
  refine ⟨by positivity, (div_le_div_iff₀ hpos hτ).mpr ?_⟩
  linarith [hsep y hy]

/-- On a hemisphere away from the equator, the density is at least one.
Thus surface L² data also meet the unweighted hypothesis for differentiation. -/
theorem memLp_of_hemisphere (hD : MeasurableSet D)
    (hsphere : ∀ y ∈ D, ‖y‖ ^ 2 + h y ^ 2 = 1) (hsep : ∀ y ∈ D, 0 < |h y|)
    (hf : MemLp f 2 (capMeasure D (fun y => 1 / |h y|))) :
    MemLp f 2 (volume.restrict D) := by
  have hle : (1 : E m → ENNReal) ≤ᵐ[volume.restrict D]
      (fun y => ENNReal.ofReal (1 / |h y|)) := by
    filter_upwards [ae_restrict_mem hD] with y hy
    change 1 ≤ ENNReal.ofReal (1 / |h y|)
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ (hsep y hy), one_mul]
    nlinarith [hsphere y hy, sq_nonneg ‖y‖, sq_abs (h y)]
  apply hf.mono_measure
  simpa only [capMeasure, withDensity_one] using withDensity_mono hle

/-- Differentiate the sum of the two extensions. The direction may be any
Euclidean unit vector, including each tangential axis and the height axis. -/
theorem capExtension_add_lineDeriv_bound (c : CapChart D h ω M) (c' : CapChart D' h' ω' M)
    (hf : MemLp f 2 (volume.restrict D)) (hf' : MemLp f' 2 (volume.restrict D'))
    (hp : ∀ y ∈ D, ‖y‖ ^ 2 + h y ^ 2 ≤ 1) (hp' : ∀ y ∈ D', ‖y‖ ^ 2 + h' y ^ 2 ≤ 1)
    {v : E m × ℝ} (hv : ‖v.1‖ ^ 2 + v.2 ^ 2 ≤ 1) (hH : 0 ≤ H) :
    CapSlabBound (fun z => lineDeriv ℝ (fun w : E m × ℝ =>
      capExtension D h ω f w.1 w.2 + capExtension D' h' ω' f' w.1 w.2) z v) H
      (2 * (H * (2 * π) ^ m * M) *
        ((∫ y in D, ω y * ‖f y‖ ^ 2) + ∫ y in D', ω' y * ‖f' y‖ ^ 2)) := by
  have ha (y) (hy : y ∈ D) := norm_capSymbol_le_one hv (hp y hy)
  have ha' (y) (hy : y ∈ D') := norm_capSymbol_le_one hv (hp' y hy)
  have hd (z : E m × ℝ) : HasLineDerivAt ℝ (fun w : E m × ℝ =>
      capExtension D h ω f w.1 w.2 + capExtension D' h' ω' f' w.1 w.2)
      (capExtension D h ω (fun y => capSymbol h v y * f y) z.1 z.2 +
        capExtension D' h' ω' (fun y => capSymbol h' v y * f' y) z.1 z.2) z v :=
    HasDerivAt.add (c.hasLineDerivAt hf ha z) (c'.hasLineDerivAt hf' ha' z)
  simp_rw [fun z => (hd z).lineDeriv]
  rw [mul_assoc 2, mul_add (H * (2 * π) ^ m * M)]
  exact (c.mul_slab_bound hf (measurable_capSymbol c.height v) ha hH).add
    (c'.mul_slab_bound hf' (measurable_capSymbol c'.height v) ha' hH)

end Gap
