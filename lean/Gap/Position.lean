-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
namespace Gap

/-! # The position field from exponential Gauss–Green

For a unit direction `v`, set `a x = ⟪N x, v⟫` and `b x = ⟪v, x⟫`. Test
exponential Gauss–Green at `t • v` and cancel one factor of `t` away from zero.
The value at zero then gives `∫ a = 0` for the wall measure. The derivative
gives `∫ a * b = volume.real U`, so subtracting `b x₀` from `b` leaves this
moment unchanged. Summing over an orthonormal basis recovers the full flux.
-/

/-- Differentiate a weighted exponential integral at frequency zero. The absolute
first moment dominates the derivative for every real frequency. -/
private theorem position_transform_deriv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a b : α → ℝ} (ha : Integrable a μ) (hb : Measurable b)
    (hab : Integrable (fun x => a x * b x) μ) :
    HasDerivAt (fun t : ℝ =>
      ∫ x, (a x : ℂ) * Complex.exp ((↑(t * b x) : ℂ) * Complex.I) ∂μ)
      ((↑(∫ x, a x * b x ∂μ) : ℂ) * Complex.I) 0 := by
  let e (t : ℝ) (x : α) := Complex.exp ((↑(t * b x) : ℂ) * Complex.I)
  let F (t : ℝ) (x : α) := (a x : ℂ) * e t x
  let F' (t : ℝ) (x : α) := (↑(a x * b x) : ℂ) * Complex.I * e t x
  have he (t : ℝ) : Measurable (e t) := by unfold e; fun_prop
  have hF (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (ha.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul (he t).aestronglyMeasurable
  have hF₀ : Integrable (F 0) μ := by
    simpa [F, e] using (ha.ofReal (𝕜 := ℂ))
  have hF'₀ : Integrable (F' 0) μ := by
    simpa [F', e] using (hab.ofReal (𝕜 := ℂ)).mul_const Complex.I
  have bound : ∀ᵐ x ∂μ, ∀ t ∈ (univ : Set ℝ), ‖F' t x‖ ≤ ‖a x * b x‖ :=
    ae_of_all _ fun x t _ => by
      simp only [F', e, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
        Complex.norm_real, mul_one, le_refl]
  have hd : ∀ᵐ x ∂μ, ∀ t ∈ (univ : Set ℝ),
      HasDerivAt (fun s => F s x) (F' t x) t := by
    refine ae_of_all _ fun x t _ => ?_
    have h := (((hasDerivAt_id' t).mul_const (b x)).ofReal_comp.mul_const Complex.I).cexp
    simpa only [F, F', e, one_mul, mul_one, Complex.ofReal_one, Complex.ofReal_mul,
      mul_assoc, mul_comm, mul_left_comm]
      using h.const_mul (a x : ℂ)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (μ := μ) Filter.univ_mem
    (Eventually.of_forall hF) hF₀ hF'₀.aestronglyMeasurable bound hab.norm hd
  simpa only [F, F', e, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    integral_mul_const, integral_complex_ofReal] using key.2

/-- After cancellation away from zero, continuity fixes the missing value.
The derivatives therefore agree as well. -/
private theorem position_value_deriv {f g : ℝ → ℂ} {p q : ℂ}
    (hf : HasDerivAt f p 0) (hg : HasDerivAt g q 0)
    (he : ∀ t : ℝ, t ≠ 0 → f t = g t) : f 0 = g 0 ∧ p = q := by
  have hne : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with t ht using he t ht
  have h₀ : f 0 = g 0 := tendsto_nhds_unique_of_eventuallyEq
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hne
  have hfg : f = g := by
    funext t
    by_cases ht : t = 0
    · exact ht.symm ▸ h₀
    · exact he t ht
  exact ⟨h₀, (hfg ▸ hf : HasDerivAt g p 0).unique hg⟩

variable {d : ℕ}
local notation "PosE" n:max => EuclideanSpace ℝ (Fin n)

/-- A bounded carrier suffices for the first moment of every coordinate. -/
private theorem position_coord_integrable {ν : Measure (PosE d)} [IsFiniteMeasure ν]
    {s : Set (PosE d)} (hs : Bornology.IsBounded s) (hc : ∀ᵐ x ∂ν, x ∈ s) (v : PosE d) :
    Integrable (fun x => ⟪v, x⟫) ν := by
  obtain ⟨R, hR⟩ := hs.exists_norm_le
  refine (integrable_const (‖v‖ * R)).mono' (by fun_prop) ?_
  filter_upwards [hc] with x hx
  exact (norm_inner_le_norm v x).trans (mul_le_mul_of_nonneg_left (hR x hx) (norm_nonneg v))

variable {U B : Set (PosE d)} {μ : Measure (PosE d)} [IsFiniteMeasure μ] {N : PosE d → PosE d}
  (hU : IsOpen U) (hUb : Bornology.IsBounded U)
  (hB : Bornology.IsBounded B) (hμ : ∀ᵐ x ∂μ, x ∈ B)
  (hN : Measurable N) (hu : ∀ x, ‖N x‖ = 1)
  (hGG : ∀ z : PosE d, (∫ x, (⟪z, N x⟫ : ℂ) * Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) ∂μ) =
    Complex.I * (‖z‖ : ℂ)^2 * (∫ x in U, Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I)))

include hU hUb hB hμ hN hu hGG

/-- The projection of the position field onto any unit direction has normal
flux equal to the volume. The centre need not lie in the domain. -/
theorem position_directional (v : PosE d) (hv : ‖v‖ = 1) (x₀ : PosE d) :
    Integrable (fun x => ⟪N x, v⟫ * ⟪v, x - x₀⟫) μ ∧
    (∫ x, ⟪N x, v⟫ * ⟪v, x - x₀⟫ ∂μ) = volume.real U := by
  let a (x : PosE d) := ⟪N x, v⟫
  let b (x : PosE d) := ⟪v, x⟫
  have hma : Measurable a := by unfold a; fun_prop
  have hmb : Measurable b := by unfold b; fun_prop
  have hle : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1 := ae_of_all _ fun x => by
    simpa only [a, hu, hv, mul_one] using norm_inner_le_norm (𝕜 := ℝ) (N x) v
  have ha : Integrable a μ := (integrable_const (1 : ℝ)).mono' hma.aestronglyMeasurable hle
  have hab : Integrable (fun x => a x * b x) μ :=
    (position_coord_integrable hB hμ v).bdd_mul hma.aestronglyMeasurable hle
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hb : Integrable b (volume.restrict U) :=
    position_coord_integrable hUb (ae_restrict_mem hU.measurableSet) v
  -- At zero, the factor t makes the product-rule term containing the
  -- derivative of the volume transform vanish.
  have hL := position_transform_deriv ha hmb hab
  have hV := position_transform_deriv (μ := volume.restrict U)
    (integrable_const (1 : ℝ)) hmb (by simpa only [one_mul] using hb)
  simp only [Complex.ofReal_one, one_mul] at hV
  have hR := ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const Complex.I).mul hV
  have he (t : ℝ) (ht : t ≠ 0) :
      (∫ x, (a x : ℂ) * Complex.exp ((↑(t * b x) : ℂ) * Complex.I) ∂μ) =
        (t : ℂ) * Complex.I * (∫ x in U, Complex.exp ((↑(t * b x) : ℂ) * Complex.I)) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht)
    calc
      _ = (∫ x, (⟪t • v, N x⟫ : ℂ) *
          Complex.exp ((⟪t • v, x⟫ : ℂ) * Complex.I) ∂μ) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [a, b, real_inner_smul_left, real_inner_comm (N x) v,
          Complex.ofReal_mul, mul_assoc]
      _ = _ := hGG (t • v)
      _ = _ := by
        rw [← Complex.ofReal_pow, norm_smul, hv, mul_one, Real.norm_eq_abs,
          sq_abs, Complex.ofReal_pow]
        simp only [real_inner_smul_left, b]
        ring
  obtain ⟨hz, hd⟩ := position_value_deriv hL hR he
  have hzero : (∫ x, a x ∂μ) = 0 := by
    simpa only [Pi.mul_apply, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      integral_complex_ofReal, Complex.ofReal_eq_zero] using hz
  have hfirst : (↑(∫ x, a x * b x ∂μ) : ℂ) * Complex.I = Complex.I * (volume.real U : ℂ) := by
    simpa only [zero_mul, Complex.ofReal_zero, Complex.ofReal_one, one_mul, add_zero,
      Complex.exp_zero, setIntegral_const, Complex.real_smul, mul_one] using hd
  rw [mul_comm Complex.I] at hfirst
  have hm := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hfirst)
  simp_rw [inner_sub_right, mul_sub]
  refine ⟨hab.sub (ha.mul_const (b x₀)), ?_⟩
  change (∫ x, a x * b x - a x * b x₀ ∂μ) = _
  rw [integral_sub hab (ha.mul_const _), integral_mul_const, hm, hzero, zero_mul, sub_zero]

/-- The position field has total normal flux `d * volume.real U`. Openness
supplies measurability for restricted volume. The wall measure only needs
to be carried almost everywhere by a bounded set, with measurable unit normal.
Exponential Gauss–Green is the sole input relating the wall to the domain. -/
theorem position_integrable_and_divergence (x₀ : PosE d) :
    Integrable (fun x => ⟪N x, x - x₀⟫) μ ∧
    (∫ x, ⟪N x, x - x₀⟫ ∂μ) = (d : ℝ) * volume.real U := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let f (i : Fin d) (x : PosE d) := ⟪N x, e i⟫ * ⟪e i, x - x₀⟫
  have hi (i : Fin d) : Integrable (f i) μ ∧ (∫ x, f i x ∂μ) = volume.real U :=
    position_directional hU hUb hB hμ hN hu hGG (e i) (e.norm_eq_one i) x₀
  have hsum (x : PosE d) : ⟪N x, x - x₀⟫ = ∑ i, f i x :=
    (e.sum_inner_mul_inner (N x) (x - x₀)).symm
  simp_rw [hsum]
  refine ⟨integrable_finsetSum _ fun i _ => (hi i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (hi i).1]
  simp [fun i => (hi i).2]

end Gap
