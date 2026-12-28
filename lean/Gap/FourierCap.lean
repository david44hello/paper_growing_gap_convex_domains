-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

/-!
# Fourier mass in a ball and small translations

We average over differences of two frequencies in a smaller ball. The resulting
spatial integrand is a cosine times the squared modulus of the Fourier transform
of that ball. The domain's phase bound is used only to bound the cosine below.
-/

@[expose] public section

open MeasureTheory Metric
open scoped InnerProductSpace Pointwise ComplexConjugate

namespace Gap

noncomputable section

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {U : Set (E d)}

/-- Plane-wave integral with positive sign and no factor of 2π. -/
def X (U : Set (E d)) (ξ : E d) : ℂ :=
  ∫ x in U, Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I)

theorem continuous_X (hU : Bornology.IsBounded U) : Continuous (X U) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  unfold X
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · intro ξ
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact fun ξ => .of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le
  · exact .of_forall fun x => by fun_prop

theorem norm_X_le (hU : Bornology.IsBounded U) (ξ : E d) : ‖X U ξ‖ ≤ volume.real U := by
  unfold X
  simpa using norm_setIntegral_le_of_norm_le_const_ae
    (f := fun x => Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I))
    (μ := volume) (C := 1) hU.measure_lt_top
    (.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)

@[simp] theorem X_zero (U : Set (E d)) : X U 0 = (volume.real U : ℂ) := by
  simp [X]

private theorem phase_sub (t a b : ℝ) :
    Complex.exp (((t + (a - b) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (t * Complex.I) *
        (Complex.exp (a * Complex.I) * conj (Complex.exp (b * Complex.I))) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_add, Complex.ofReal_sub]
  congr 1
  ring

/-- The phase shift gives a cosine factor, since the unshifted complex
correlation is real. The two variables are independent copies of volume on U. -/
theorem integral_cos_sub_eq_X (hU : Bornology.IsBounded U) (ξ : E d) (t : ℝ) :
    (∫ xy, Real.cos (t + ⟪ξ, xy.1 - xy.2⟫_ℝ)
      ∂(volume.restrict U).prod (volume.restrict U)) = Real.cos t * ‖X U ξ‖ ^ 2 := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  let f := fun x => Complex.exp ((⟪ξ, x⟫_ℝ : ℂ) * Complex.I)
  let g := fun xy : E d × E d =>
    Complex.exp (((t + ⟪ξ, xy.1 - xy.2⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have hg : Integrable g ((volume.restrict U).prod (volume.restrict U)) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1
      (.of_forall fun xy => (Complex.norm_exp_ofReal_mul_I _).le)
    unfold g
    fun_prop
  have he : g = fun xy => Complex.exp (t * Complex.I) * (f xy.1 * conj (f xy.2)) := by
    funext xy
    unfold g f
    rw [inner_sub_right, phase_sub]
  have h := integral_re hg
  change (∫ xy, (g xy).re ∂(volume.restrict U).prod (volume.restrict U)) =
    (∫ xy, g xy ∂(volume.restrict U).prod (volume.restrict U)).re at h
  have hr (xy : E d × E d) : (g xy).re = Real.cos (t + ⟪ξ, xy.1 - xy.2⟫_ℝ) :=
    Complex.exp_ofReal_mul_I_re _
  simp_rw [hr] at h
  rw [h, he, integral_const_mul, integral_prod_mul f (fun y => conj (f y)),
    integral_conj, Complex.mul_conj', ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  rfl

/-- An exact identity for any two bounded sets. No restriction on the
central frequency or on the phases is needed to exchange the two pairs. -/
theorem fourier_pair_identity {B : Set (E d)} (hU : Bornology.IsBounded U)
    (hB : Bornology.IsBounded B) (z₀ : E d) :
    (∫ pq, ‖X U (z₀ + (pq.1 - pq.2))‖ ^ 2
      ∂(volume.restrict B).prod (volume.restrict B)) =
    ∫ xy, Real.cos ⟪z₀, xy.1 - xy.2⟫_ℝ * ‖X B (xy.1 - xy.2)‖ ^ 2
      ∂(volume.restrict U).prod (volume.restrict U) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  let f := fun (pq xy : E d × E d) => Real.cos ⟪z₀ + (pq.1 - pq.2), xy.1 - xy.2⟫_ℝ
  have hf : Integrable (Function.uncurry f)
      (((volume.restrict B).prod (volume.restrict B)).prod
        ((volume.restrict U).prod (volume.restrict U))) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1 ?_
    · simp only [f]
      fun_prop
    · exact .of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  refine Eq.trans ?_ ((integral_integral_swap hf).trans ?_)
  · apply integral_congr_ae
    refine .of_forall fun pq => ?_
    simpa [f] using (integral_cos_sub_eq_X hU (z₀ + (pq.1 - pq.2)) 0).symm
  · apply integral_congr_ae
    refine .of_forall fun xy => ?_
    simp only [f, inner_add_left, real_inner_comm (xy.1 - xy.2) (_ - _)]
    exact integral_cos_sub_eq_X hB (xy.1 - xy.2) _

private theorem cos_lower_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : Real.cos 1 ≤ Real.cos t := by
  rw [← Real.cos_abs t]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) ht

/-- Positivity in a neighborhood of zero follows from continuity. Both
the neighborhood and the lower bound depend only on the frequency ball. -/
theorem exists_X_ball_lower {s : ℝ} (hs : 0 < s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ z ∈ ball (0 : E d) ρ,
      (volume.real (ball (0 : E d) s)) ^ 2 / 2 ≤ ‖X (ball (0 : E d) s) z‖ ^ 2 := by
  let B := ball (0 : E d) s
  have hB : Bornology.IsBounded B := isBounded_ball
  have hpos : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hs).ne' hB.measure_lt_top.ne
  have hcont : Continuous (fun z => ‖X B z‖ ^ 2) := (continuous_X hB).norm.pow 2
  have hzero : volume.real B ^ 2 / 2 < ‖X B 0‖ ^ 2 := by
    rw [X_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    exact half_lt_self (by positivity)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp
    (hcont.continuousAt.preimage_mem_nhds (lt_mem_nhds hzero))
  exact ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun _ hz =>
    le_of_lt (h (ball_subset_ball (min_le_left _ _) hz))⟩

private theorem integrable_indicator_sub {S : Set (E d)} (hS : MeasurableSet S)
    (μ : Measure (E d × E d)) [IsFiniteMeasure μ] :
    Integrable (fun xy => S.indicator (fun _ => (1 : ℝ)) (xy.1 - xy.2)) μ := by
  refine Integrable.of_bound
    (((measurable_const.indicator hS).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
    1 (.of_forall fun xy => ?_)
  by_cases h : xy.1 - xy.2 ∈ S <;> simp [h]

private theorem overlap_eq_integral (hU : MeasurableSet U) (z : E d) :
    volume.real (U ∩ (z +ᵥ U)) = ∫ x in U, U.indicator (fun _ => (1 : ℝ)) (x - z) := by
  have he : z +ᵥ U = (fun x => x - z) ⁻¹' U := by
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, sub_eq_neg_add, Set.mem_preimage]
  rw [he]
  have hm : MeasurableSet ((fun x => x - z) ⁻¹' U) :=
    hU.preimage (measurable_id.sub measurable_const)
  rw [← integral_indicator_one (μ := volume) (hU.inter hm)]
  rw [← integral_indicator hU]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ U <;> by_cases hxz : x - z ∈ U <;> simp [hx, hxz]

private theorem displacement_eq_integral {D : Set (E d)} (hU : MeasurableSet U)
    (hD : MeasurableSet D) (x : E d) :
    (∫ z in D, U.indicator (fun _ => (1 : ℝ)) (x - z)) =
    ∫ y in U, D.indicator (fun _ => (1 : ℝ)) (x - y) := by
  rw [← integral_indicator hD, ← integral_indicator hU]
  conv_rhs => rw [← integral_sub_left_eq_self _ volume x]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  by_cases hz : z ∈ D <;> by_cases hxz : x - z ∈ U <;> simp [hz, hxz]

/-- Integrability needed to integrate a pointwise overlap bound in z. -/
theorem integrableOn_overlap {D : Set (E d)} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hDb : Bornology.IsBounded D) :
    IntegrableOn (fun z => volume.real (U ∩ (z +ᵥ U))) D := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  simp_rw [overlap_eq_integral hU]
  exact (integrable_indicator_sub hU
    ((volume.restrict U).prod (volume.restrict D))).integral_prod_right

/-- Fubini and invariance under reflection and translation turn integrated
overlap into the measure of pairs whose displacement lies in D. -/
theorem integral_overlap_eq_pairs {D : Set (E d)} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hD : MeasurableSet D) (hDb : Bornology.IsBounded D) :
    (∫ z in D, volume.real (U ∩ (z +ᵥ U))) =
    ∫ xy, D.indicator (fun _ => (1 : ℝ)) (xy.1 - xy.2)
      ∂(volume.restrict U).prod (volume.restrict U) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have h := integrable_indicator_sub hU ((volume.restrict U).prod (volume.restrict D))
  simp_rw [overlap_eq_integral hU]
  rw [← integral_integral_swap (f := fun x z => U.indicator (fun _ => (1 : ℝ)) (x - z)) h,
    integral_prod _ (integrable_indicator_sub hD _)]
  simp_rw [displacement_eq_integral hU hD]

/-- Compare the image of S under q ↦ a - q with an enclosing set T.
The invariance identity is used on the whole space with an indicator. -/
private theorem integral_sub_on_le {S T : Set (E d)} {f : E d → ℝ}
    (hS : MeasurableSet S) (a : E d) (hsub : ∀ q ∈ S, a - q ∈ T)
    (hf : IntegrableOn f T) (hpos : ∀ x, 0 ≤ f x) :
    (∫ q in S, f (a - q)) ≤ ∫ ξ in T, f ξ := by
  let A := (fun ξ => a - ξ) ⁻¹' S
  have hA : MeasurableSet A := hS.preimage (measurable_const.sub measurable_id)
  have hAT : A ⊆ T := by
    intro ξ hξ
    simpa using hsub (a - ξ) hξ
  refine le_trans (b := ∫ ξ in A, f ξ) (le_of_eq ?_)
    (setIntegral_mono_set hf (.of_forall hpos) hAT.eventuallySubset)
  rw [← integral_indicator hS, ← integral_indicator hA]
  conv_rhs => rw [← integral_sub_left_eq_self _ volume a]
  apply integral_congr_ae
  refine .of_forall fun q => ?_
  by_cases hq : q ∈ S <;> simp [A, hq]

private theorem integrable_X_sq_comp {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (hU : Bornology.IsBounded U) {g : α → E d} (hg : Continuous g) :
    Integrable (fun a => ‖X U (g a)‖ ^ 2) μ := by
  refine Integrable.of_bound (((continuous_X hU).comp hg).norm.pow 2).aestronglyMeasurable
    (volume.real U ^ 2) (.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_X_le hU _) _

/-- For each p in the small ball, the image of the small ball under
q ↦ z₀ + p - q lies in the target ball.
Integrating over the other frequency costs one factor of the small ball's volume. -/
theorem fourier_pair_upper (hU : Bornology.IsBounded U) (z₀ : E d) {r : ℝ} (hr : 0 < r) :
    (∫ pq, ‖X U (z₀ + (pq.1 - pq.2))‖ ^ 2
      ∂(volume.restrict (ball (0 : E d) (r / 3))).prod
        (volume.restrict (ball (0 : E d) (r / 3)))) ≤
    volume.real (ball (0 : E d) (r / 3)) * ∫ ξ in ball z₀ r, ‖X U ξ‖ ^ 2 := by
  let B := ball (0 : E d) (r / 3)
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr
    (isBounded_ball.measure_lt_top.ne)
  let : IsFiniteMeasure (volume.restrict (ball z₀ r)) := isFiniteMeasure_restrict.mpr
    (isBounded_ball.measure_lt_top.ne)
  have hi := integrable_X_sq_comp ((volume.restrict B).prod (volume.restrict B))
    hU (g := fun pq => z₀ + (pq.1 - pq.2)) (by fun_prop)
  rw [integral_prod _ hi, ← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_ae hi.integral_prod_left (integrable_const _)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : E d))
    (ε := r / 3))] with p hp
  simp only [← add_sub_assoc]
  refine integral_sub_on_le measurableSet_ball (z₀ + p) ?_
    (integrable_X_sq_comp _ hU continuous_id) (fun _ => sq_nonneg _)
  intro q hq
  rw [mem_ball, dist_eq_norm, show z₀ + p - q - z₀ = p - q by abel]
  rw [mem_ball, dist_zero_right] at hp hq
  linarith [norm_sub_le p q]

/-- The phase condition makes the spatial integrand nonnegative on all
pairs. Only pairs with displacement in D need a quantitative bound on X B. -/
theorem fourier_pair_lower {B D : Set (E d)} (hU : MeasurableSet U)
    (hUb : Bornology.IsBounded U) (hB : Bornology.IsBounded B)
    (hD : MeasurableSet D) (hDb : Bornology.IsBounded D) (z₀ : E d)
    (hphase : ∀ x ∈ U, ∀ y ∈ U, |⟪z₀, x - y⟫_ℝ| ≤ 1)
    {a : ℝ} (hX : ∀ z ∈ D, a ≤ ‖X B z‖ ^ 2) :
    (Real.cos 1 * a) * (∫ z in D, volume.real (U ∩ (z +ᵥ U))) ≤
    ∫ pq, ‖X U (z₀ + (pq.1 - pq.2))‖ ^ 2
      ∂(volume.restrict B).prod (volume.restrict B) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  rw [fourier_pair_identity hUb hB, integral_overlap_eq_pairs hU hUb hD hDb,
    ← integral_const_mul]
  have hi := integrable_X_sq_comp ((volume.restrict U).prod (volume.restrict U))
    hB (g := fun xy => xy.1 - xy.2) (by fun_prop)
  refine integral_mono_ae ((integrable_indicator_sub hD _).const_mul _)
    (hi.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun xy => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (hU.prod hU)] with xy hxy
  have hc := cos_lower_of_abs_le_one (hphase _ hxy.1 _ hxy.2)
  by_cases hz : xy.1 - xy.2 ∈ D
  · rw [Set.indicator_of_mem hz, mul_one]
    exact (mul_le_mul_of_nonneg_left (hX _ hz) Real.cos_one_pos.le).trans
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  · rw [Set.indicator_of_notMem hz, mul_zero]
    exact mul_nonneg (Real.cos_one_pos.le.trans hc) (sq_nonneg _)

/-- Full-dimensional version of the Fourier estimate in §5. The proof takes
c = cos(1) times half the volume of the ball of radius r/3. Continuity at zero
selects ρ for that same ball. Both constants are independent of U and z₀.
Boundedness gives finite measure, openness gives measurability, and the phase
bound prevents a negative contribution from distant pairs. -/
theorem fourier_cap (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ U : Set (E d), Bornology.IsBounded U → IsOpen U → ∀ z₀ : E d,
        (∀ x ∈ U, ∀ y ∈ U, |⟪z₀, x - y⟫_ℝ| ≤ 1) →
        c * (∫ z in ball (0 : E d) ρ, volume.real (U ∩ (z +ᵥ U))) ≤
          ∫ ξ in ball z₀ r, ‖X U ξ‖ ^ 2 := by
  let B := ball (0 : E d) (r / 3)
  have hs : 0 < r / 3 := by positivity
  have hB : Bornology.IsBounded B := isBounded_ball
  have hvol : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hs).ne' hB.measure_lt_top.ne
  obtain ⟨ρ, hρ, hρ₁, hX⟩ := exists_X_ball_lower (d := d) hs
  refine ⟨Real.cos 1 * volume.real B / 2, ρ,
    div_pos (mul_pos Real.cos_one_pos hvol) two_pos, hρ, hρ₁, ?_⟩
  intro U hUb hU z₀ hphase
  have hl := fourier_pair_lower hU.measurableSet hUb hB measurableSet_ball isBounded_ball
    z₀ hphase hX
  apply le_of_mul_le_mul_left _ hvol
  refine le_trans (le_of_eq ?_) (hl.trans (fourier_pair_upper hUb z₀ hr))
  change volume.real B * (Real.cos 1 * volume.real B / 2 * _) =
    Real.cos 1 * (volume.real B ^ 2 / 2) * _
  ring

/-- Integrate a uniform overlap estimate on the closed unit ball. In the
application to modes, A is the count and L is twice the density bound.
The same constant works for all A and all nonnegative L. -/
theorem fourier_cap_of_overlap (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (E d), Bornology.IsBounded U → IsOpen U → ∀ z₀ : E d,
      (∀ x ∈ U, ∀ y ∈ U, |⟪z₀, x - y⟫_ℝ| ≤ 1) →
      ∀ A L : ℝ, 0 ≤ L → (∀ z : E d, ‖z‖ ≤ 1 → A ≤ L * volume.real (U ∩ (z +ᵥ U))) →
      c * A ≤ L * ∫ ξ in ball z₀ r, ‖X U ξ‖ ^ 2 := by
  obtain ⟨c, ρ, hc, hρ, hρ₁, hcap⟩ := fourier_cap d hr
  let D := ball (0 : E d) ρ
  have hD : Bornology.IsBounded D := isBounded_ball
  have hvol : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hρ).ne' hD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  refine ⟨c * volume.real D, mul_pos hc hvol, ?_⟩
  intro U hUb hU z₀ hphase A L hL hoverlap
  have hl : (∫ _ in D, A) ≤ ∫ z in D, L * volume.real (U ∩ (z +ᵥ U)) := by
    apply integral_mono_ae (integrable_const _)
      ((integrableOn_overlap hU.measurableSet hUb hD).const_mul L)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_ball (x := (0 : E d))
      (ε := ρ))] with z hz
    rw [mem_ball, dist_zero_right] at hz
    exact hoverlap z (hz.le.trans hρ₁)
  rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hl
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hl hc.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hcap U hUb hU z₀ hphase) hL

end

end Gap
