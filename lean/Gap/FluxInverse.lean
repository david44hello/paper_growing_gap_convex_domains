-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Gap.Analysis
public import Gap.Flux

/-!
# The half-space flux in projected coordinates

We start after the two ordinary hemisphere changes of variables. The cosine
phase involves only the difference of the tangential coordinates. Fubini
at fixed frequency gives a compactly supported marginal in that difference.
Taking its even part allows inversion with only the real cosine transform
integrable. For smooth amplitudes this integrability follows from Schwartz
decay. No interchange with the outer frequency integral is required.
-/

@[expose] public section

namespace Gap

open MeasureTheory Filter
open scoped FourierTransform RealInnerProductSpace ContDiff ENNReal Topology

noncomputable section

local notation "Y" m:max => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {A : Y m → Y m → ℝ}

/-- Cosine integral with the unscaled phase of §4. -/
def fluxCosineTransform (A : Y m → Y m → ℝ) (z : Y m) : ℝ :=
  ∫ p, ∫ q, A p q * Real.cos ⟪q - p, z⟫

/-- Fiber integral at fixed difference `x = q - p`. -/
def fluxMarginal (A : Y m → Y m → ℝ) (x : Y m) : ℝ :=
  ∫ p, A p (p + x)

theorem hasCompactSupport_fluxMarginal (hK : HasCompactSupport A.uncurry) :
    HasCompactSupport (fluxMarginal A) := by
  obtain ⟨K, hK, hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hK
  refine HasCompactSupport.intro (hK.image (continuous_snd.sub continuous_fst)) ?_
  intro x hx
  have h (p : Y m) : A p (p + x) = 0 :=
    hzero (p, p + x) fun hp => hx ⟨_, hp, by simp⟩
  simp [fluxMarginal, h]

/-- One fixed compact set in the first coordinate suffices for all differences.
This also covers continuity by taking `n = 0`. -/
theorem contDiff_fluxMarginal {n : ℕ∞} (hA : ContDiff ℝ n A.uncurry)
    (hK : HasCompactSupport A.uncurry) : ContDiff ℝ n (fluxMarginal A) := by
  obtain ⟨K, hK, hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hK
  have hproj := hK.image continuous_fst
  have heq : fluxMarginal A = fun x => ∫ p in Prod.fst '' K, A p (p + x) := by
    funext x
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Prod.fst '' K)
      (f := fun p => A p (p + x)) fun p hp =>
      hzero (p, p + x) (fun h => hp ⟨_, h, rfl⟩)).symm
  rw [heq]
  apply ContDiff.parametric_integral (f := fun x p => A p (p + x)) hproj
    Set.Subset.rfl hproj.measure_lt_top.ne
  exact hA.comp (contDiff_snd.prodMk (contDiff_snd.add contDiff_fst))

theorem fluxCosineTransform_eq_marginal (hA : Continuous A.uncurry)
    (hK : HasCompactSupport A.uncurry) (z : Y m) :
    fluxCosineTransform A z = ∫ x, fluxMarginal A x * Real.cos ⟪x, z⟫ := by
  let f (p x : Y m) := A p (p + x) * Real.cos ⟪x, z⟫
  have hc : Continuous f.uncurry :=
    (hA.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd))).mul
      (Real.continuous_cos.comp (continuous_snd.inner continuous_const))
  have hk : HasCompactSupport f.uncurry := by
    obtain ⟨K, hK, hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hK
    refine HasCompactSupport.intro (hK.image
      (continuous_fst.prodMk (continuous_snd.sub continuous_fst))) ?_
    rintro ⟨p, x⟩ hx
    have h : A p (p + x) = 0 := hzero (p, p + x) fun hp => hx ⟨_, hp, by simp⟩
    simp [Function.uncurry, f, h]
  calc
    fluxCosineTransform A z = ∫ p, ∫ x, f p x := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simpa [f] using (integral_add_left_eq_self
        (fun q => A p q * Real.cos ⟪q - p, z⟫) p (μ := volume)).symm
    _ = ∫ x, ∫ p, f p x :=
      integral_integral_swap (hc.integrable_of_hasCompactSupport hk)
    _ = _ := by simp_rw [f, fluxMarginal, integral_mul_const]

/-! ### A real cosine transform as a complex Fourier transform -/

private def evenLift (g : Y m → ℝ) (x : Y m) : ℂ :=
  ((g x : ℂ) + (g (-x) : ℂ)) / 2

private theorem evenLift_support {g : Y m → ℝ} (hk : HasCompactSupport g) :
    HasCompactSupport (evenLift g) := by
  obtain ⟨K, hK, hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hk
  refine HasCompactSupport.intro (hK.union (hK.image continuous_neg)) ?_
  intro x hx
  have h : x ∉ K := fun h => hx (.inl h)
  have h' : -x ∉ K := fun h => hx (.inr ⟨_, h, neg_neg x⟩)
  simp [evenLift, hzero _ h, hzero _ h']

private theorem evenLift_contDiff {n : ℕ∞} {g : Y m → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (evenLift g) := by
  have hc := Complex.ofRealCLM.contDiff.comp hg
  exact (hc.add (hc.comp contDiff_neg)).div_const 2

private theorem fourier_evenLift {g : Y m → ℝ} (hg : Continuous g)
    (hk : HasCompactSupport g) (z : Y m) :
    𝓕 (evenLift g) z =
      ((∫ x, g x * Real.cos ⟪x, (2 * Real.pi) • z⟫ : ℝ) : ℂ) := by
  let e (x : Y m) := Complex.exp ((↑(-2 * Real.pi * ⟪x, z⟫) : ℂ) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hint (a : Y m → ℂ) (ha : Continuous a) :
      Integrable (fun x => a x * (g x : ℂ)) :=
    (ha.mul (Complex.continuous_ofReal.comp hg)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hk.comp_left (g := Complex.ofReal) (by simp)))
  have hneg : Integrable (fun x => e x * (g (-x) : ℂ)) := by
    simpa using (hint (fun x => e (-x)) (he.comp continuous_neg)).comp_neg
  rw [Real.fourier_eq', ← integral_complex_ofReal]
  calc
    _ = (∫ x, e x * (g x : ℂ) + e x * (g (-x) : ℂ)) / 2 := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [evenLift, smul_eq_mul, e]
      ring
    _ = (∫ x, e x * (g x : ℂ) + e (-x) * (g x : ℂ)) / 2 := by
      rw [integral_add (hint e he) hneg, integral_add (hint e he)
        (hint (fun x => e (-x)) (he.comp continuous_neg))]
      congr 2
      simpa using (integral_neg_eq_self (fun x => e x * (g (-x) : ℂ)) volume).symm
    _ = _ := by
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [e, Complex.exp_ofReal_mul_I]
      simp only [inner_neg_left, real_inner_smul_right, neg_mul, mul_neg, neg_neg,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul]
      ring

private theorem fourier_evenLift_fluxMarginal (hA : Continuous A.uncurry)
    (hK : HasCompactSupport A.uncurry) :
    𝓕 (evenLift (fluxMarginal A)) =
      fun z => (fluxCosineTransform A ((2 * Real.pi) • z) : ℂ) := by
  have hg := contDiff_fluxMarginal (n := 0) (contDiff_zero.mpr hA) hK
  funext z
  rw [fourier_evenLift hg.continuous (hasCompactSupport_fluxMarginal hK),
    fluxCosineTransform_eq_marginal hA hK]

/-- For smooth compactly supported amplitudes even the unscaled real
transform is integrable, by passing to a Schwartz function. -/
theorem integrable_fluxCosineTransform (hA : ContDiff ℝ ∞ A.uncurry)
    (hK : HasCompactSupport A.uncurry) :
    Integrable (fluxCosineTransform A) := by
  have hg := contDiff_fluxMarginal (n := ⊤) hA hK
  have hk := evenLift_support (hasCompactSupport_fluxMarginal hK)
  have hi : Integrable (𝓕 (evenLift (fluxMarginal A))) :=
    (𝓕 (hk.toSchwartzMap (evenLift_contDiff hg))).integrable
  rw [fourier_evenLift_fluxMarginal hA.continuous hK] at hi
  apply (integrable_comp_smul_iff volume _ (show 2 * Real.pi ≠ 0 by positivity)).mp
  exact hi.re

/-- Continuous version. Only the cosine transform must be integrable.
Symmetrization avoids assumptions on the sine transform. -/
theorem integral_fluxCosineTransform_of_integrable (hA : Continuous A.uncurry)
    (hK : HasCompactSupport A.uncurry) (hi : Integrable (fluxCosineTransform A)) :
    (∫ z, fluxCosineTransform A z) = (2 * Real.pi) ^ m * ∫ y, A y y := by
  have hg := contDiff_fluxMarginal (n := 0) (contDiff_zero.mpr hA) hK
  have hc := (evenLift_contDiff hg).continuous
  have hk := evenLift_support (hasCompactSupport_fluxMarginal hK)
  have hpos : 0 < 2 * Real.pi := by positivity
  -- Mathlib uses the phase -2π⟪x,z⟫. The sign drops out under
  -- symmetrization, and the dilation by 2π is undone after inversion.
  have hf : Integrable (𝓕 (evenLift (fluxMarginal A))) := by
    rw [fourier_evenLift_fluxMarginal hA hK]
    exact (hi.comp_smul hpos.ne').ofReal
  have he := (hc.integrable_of_hasCompactSupport hk).fourierInv_fourier_eq hf
    (hc.continuousAt (x := 0))
  rw [Real.fourierInv_eq', fourier_evenLift_fluxMarginal hA hK] at he
  have hzero : evenLift (fluxMarginal A) 0 = ((∫ y, A y y : ℝ) : ℂ) := by
    simp [evenLift, fluxMarginal]
  rw [hzero] at he
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, integral_complex_ofReal, Complex.ofReal_inj] at he
  rw [Measure.integral_comp_smul_of_nonneg volume (fluxCosineTransform A) _
    (hR := hpos.le), finrank_euclideanSpace_fin, smul_eq_mul] at he
  exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero m hpos.ne')).mp he

/-- Tangential inversion for an arbitrary smooth compactly supported
amplitude, with no decay assumption in the frequency variable. -/
theorem integral_fluxCosineTransform (hA : ContDiff ℝ ∞ A.uncurry)
    (hK : HasCompactSupport A.uncurry) :
    (∫ z, ∫ p, ∫ q, A p q * Real.cos ⟪q - p, z⟫) =
      (2 * Real.pi) ^ m * ∫ y, A y y :=
  integral_fluxCosineTransform_of_integrable hA.continuous hK
    (integrable_fluxCosineTransform hA hK)

/-! ### The four chart amplitudes -/

variable {w b : ℝ → ℝ}

/-- Signed normal coordinate. As in `fluxDiagonalTerm`, `true` is the upper sheet. -/
def fluxSignedHeight (s : Bool) (y : Y m) : ℝ :=
  if s then fluxHeight y else -fluxHeight y

/-- The projected normal component of `T` before multiplication by the cosine.
The factor four comes from `T` and the two absolute heights are the surface
measure denominators. Total division extends the result by zero off the balls. -/
def fluxAmplitude (w b : ℝ → ℝ) (s t : Bool) (p q : Y m) : ℝ :=
  let u := fluxSignedHeight s p
  let v := fluxSignedHeight t q
  (v - u) ^ 2 / (4 * |u| * |v|) *
    w (Real.sqrt (‖q - p‖ ^ 2 + (v - u) ^ 2)) * b u * b v

/-- The four projected integrals at one tangential frequency. -/
def fluxCosineBundle (m : ℕ) (w b : ℝ → ℝ) (z : Y m) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, fluxCosineTransform (fluxAmplitude w b s t) z

theorem continuous_fluxSignedHeight (s : Bool) : Continuous (fluxSignedHeight (m := m) s) := by
  have hc : Continuous (fluxHeight (m := m)) := by unfold fluxHeight; fun_prop
  cases s
  · exact hc.neg
  · exact hc

theorem fluxSignedHeight_eq_zero (s : Bool) {y : Y m} (hy : y ∉ Metric.ball 0 1) :
    fluxSignedHeight s y = 0 := by
  rw [Metric.mem_ball, dist_zero_right, not_lt] at hy
  have h : fluxHeight y = 0 := Real.sqrt_eq_zero_of_nonpos (by nlinarith)
  simp [fluxSignedHeight, h]

theorem fluxAmplitude_eq_zero (w b : ℝ → ℝ) (s t : Bool) {p q : Y m}
    (h : p ∉ Metric.ball 0 1 ∨ q ∉ Metric.ball 0 1) :
    fluxAmplitude w b s t p q = 0 := by
  rcases h with hp | hq
  · simp [fluxAmplitude, fluxSignedHeight_eq_zero s hp]
  · simp [fluxAmplitude, fluxSignedHeight_eq_zero t hq]

theorem hasCompactSupport_fluxAmplitude (w b : ℝ → ℝ) (s t : Bool) :
    HasCompactSupport (fluxAmplitude (m := m) w b s t).uncurry := by
  have hk := isCompact_closedBall (0 : Y m) 1
  refine HasCompactSupport.intro (hk.prod hk) ?_
  rintro ⟨p, q⟩ h
  apply fluxAmplitude_eq_zero
  exact or_iff_not_imp_left.mpr fun hp hq =>
    h ⟨Metric.ball_subset_closedBall (not_not.mp hp), Metric.ball_subset_closedBall hq⟩

/-- On the diagonal the tangential part of the chord vanishes. -/
theorem fluxAmplitude_diagonal (w b : ℝ → ℝ) (s t : Bool) (y : Y m) :
    fluxAmplitude w b s t y y = fluxDiagonalTerm w b s t y := by
  simp [fluxAmplitude, fluxSignedHeight, fluxDiagonalTerm, fluxPair, Real.sqrt_sq_eq_abs]

theorem integral_fluxAmplitude_diagonal (m : ℕ) (w b : ℝ → ℝ) (s t : Bool) :
    (∫ y : Y m, fluxAmplitude w b s t y y) =
      ∫ y in Metric.ball (0 : Y m) 1, fluxDiagonalTerm w b s t y := by
  simp_rw [← fluxAmplitude_diagonal]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy =>
    fluxAmplitude_eq_zero w b s t (.inl hy)).symm

private theorem contDiffAt_fluxSignedHeight {s : Bool} {p : Y m}
    (hp : fluxSignedHeight s p ≠ 0) {n : ℕ∞} :
    ContDiffAt ℝ n (fluxSignedHeight s) p := by
  have h : 1 - ‖p‖ ^ 2 ≠ 0 := fun h => hp (by simp [fluxSignedHeight, fluxHeight, h])
  have hc : ContDiffAt ℝ n fluxHeight p :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h
  cases s
  · exact hc.neg
  · exact hc

private theorem contDiff_radial_sq {n : ℕ∞} (hw : ContDiff ℝ n w)
    (hw0 : ∀ r : ℝ, 0 ≤ r → r < 1 → w r = 0) :
    ContDiff ℝ n (fun r => w (Real.sqrt r)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases h : r = 0
  · subst r
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Real.continuous_sqrt.continuousAt.eventually
      (gt_mem_nhds (show Real.sqrt 0 < 1 by simp))] with x hx
    exact hw0 _ (Real.sqrt_nonneg _) hx
  · exact hw.contDiffAt.comp r (contDiffAt_id.sqrt h)

private theorem eventually_cutoff_zero (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0)
    {s : Bool} {p : Y m} (hp : |fluxSignedHeight s p| < 1 / 16) :
    ∀ᶠ y in 𝓝 p, b (fluxSignedHeight s y) = 0 := by
  filter_upwards [(continuous_fluxSignedHeight s).abs.continuousAt.eventually
    (gt_mem_nhds hp)] with y hy
  exact hb0 _ (le_of_lt hy)

/-- Even the closure of the nonzero locus stays away from both equators. -/
theorem fluxAmplitude_tsupport_heights (w : ℝ → ℝ)
    (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0) (s t : Bool) {p q : Y m}
    (ha : (p, q) ∈ tsupport (fluxAmplitude w b s t).uncurry) :
    1 / 16 ≤ |fluxSignedHeight s p| ∧ 1 / 16 ≤ |fluxSignedHeight t q| := by
  constructor
  · refine le_of_not_gt fun hlt => (notMem_tsupport_iff_eventuallyEq.mpr ?_) ha
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_cutoff_zero hb0 hlt)]
      with y hy
    simp [Function.uncurry, fluxAmplitude, hy]
  · refine le_of_not_gt fun hlt => (notMem_tsupport_iff_eventuallyEq.mpr ?_) ha
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_cutoff_zero hb0 hlt)]
      with y hy
    simp [Function.uncurry, fluxAmplitude, hy]

/-- Off the closed support the amplitude vanishes locally. On the support
both heights and their absolute values are smooth with nonzero denominator. -/
private theorem contDiff_fluxAmplitude_aux {n : ℕ∞}
    (hw : ContDiff ℝ n (fun r => w (Real.sqrt r))) (hb : ContDiff ℝ n b)
    (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0) (s t : Bool) :
    ContDiff ℝ n (fluxAmplitude (m := m) w b s t).uncurry := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (fluxAmplitude w b s t).uncurry
  case neg =>
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx)
  obtain ⟨hp', hq'⟩ := fluxAmplitude_tsupport_heights w hb0 s t (p := x.1) (q := x.2) hx
  have hp : fluxSignedHeight s x.1 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hp')
  have hq : fluxSignedHeight t x.2 ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by norm_num) hq')
  have hu : ContDiffAt ℝ n (fun y : Y m × Y m => fluxSignedHeight s y.1) x :=
    (contDiffAt_fluxSignedHeight hp).comp x contDiffAt_fst
  have hv : ContDiffAt ℝ n (fun y : Y m × Y m => fluxSignedHeight t y.2) x :=
    (contDiffAt_fluxSignedHeight hq).comp x contDiffAt_snd
  have hsq := (hv.sub hu).pow 2
  have hd := (contDiffAt_const (c := (4 : ℝ))).mul (hu.abs hp) |>.mul (hv.abs hq)
  have hne : 4 * |fluxSignedHeight s x.1| * |fluxSignedHeight t x.2| ≠ 0 := by
    positivity
  have hlen : ContDiffAt ℝ n (fun y : Y m × Y m => ‖y.2 - y.1‖ ^ 2) x :=
    (contDiffAt_snd.sub contDiffAt_fst).norm_sq ℝ
  exact ((((hsq.div hd hne).mul (hw.contDiffAt.comp x (hlen.add hsq))).mul
    (hb.contDiffAt.comp x hu)).mul (hb.contDiffAt.comp x hv))

/-- Continuity needs the normal cutoff only. -/
theorem continuous_fluxAmplitude (hw : Continuous w) (hb : Continuous b)
    (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0) (s t : Bool) :
    Continuous (fluxAmplitude (m := m) w b s t).uncurry :=
  (contDiff_fluxAmplitude_aux (n := 0) (w := w)
    (contDiff_zero.mpr (hw.comp Real.continuous_sqrt)) (contDiff_zero.mpr hb) hb0 s t).continuous

/-- The inner radial cutoff also removes the possible singularity at a zero chord. -/
theorem contDiff_fluxAmplitude (hw : ContDiff ℝ ∞ w) (hb : ContDiff ℝ ∞ b)
    (hw0 : ∀ r : ℝ, 0 ≤ r → r < 1 → w r = 0) (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0)
    (s t : Bool) : ContDiff ℝ ∞ (fluxAmplitude (m := m) w b s t).uncurry :=
  contDiff_fluxAmplitude_aux (n := ⊤) (w := w) (contDiff_radial_sq hw hw0) hb hb0 s t

theorem integrable_fluxCosineBundle (m : ℕ) (hw : ContDiff ℝ ∞ w) (hb : ContDiff ℝ ∞ b)
    (hw0 : ∀ r : ℝ, 0 ≤ r → r < 1 → w r = 0) (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0) :
    Integrable (fluxCosineBundle m w b) := by
  unfold fluxCosineBundle
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
    integrable_fluxCosineTransform (contDiff_fluxAmplitude hw hb hw0 hb0 s t)
      (hasCompactSupport_fluxAmplitude w b s t)

/-! ### Inversion of the sum

We first combine the four amplitudes at a fixed frequency. Consequently
in the continuous case the decay input may concern the sum alone.
-/

/-- The amplitude summed over both hemisphere choices at both points. -/
def fluxAmplitudeSum (w b : ℝ → ℝ) (p q : Y m) : ℝ :=
  ∑ s : Bool, ∑ t : Bool, fluxAmplitude w b s t p q

theorem continuous_fluxAmplitudeSum (hw : Continuous w) (hb : Continuous b)
    (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0) :
    Continuous (fluxAmplitudeSum (m := m) w b).uncurry := by
  unfold fluxAmplitudeSum Function.uncurry
  exact continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
    continuous_fluxAmplitude hw hb hb0 s t

theorem hasCompactSupport_fluxAmplitudeSum (w b : ℝ → ℝ) :
    HasCompactSupport (fluxAmplitudeSum (m := m) w b).uncurry := by
  have hk := isCompact_closedBall (0 : Y m) 1
  refine HasCompactSupport.intro (hk.prod hk) ?_
  rintro ⟨p, q⟩ h
  have hout : p ∉ Metric.ball 0 1 ∨ q ∉ Metric.ball 0 1 :=
    or_iff_not_imp_left.mpr fun hp hq =>
      h ⟨Metric.ball_subset_closedBall (not_not.mp hp), Metric.ball_subset_closedBall hq⟩
  simp [Function.uncurry, fluxAmplitudeSum, fluxAmplitude_eq_zero w b _ _ hout]

private theorem integral_sum_sheets {X : Type*} [MeasureSpace X]
    (f : Bool → Bool → X → ℝ) (hi : ∀ s t, Integrable (f s t)) :
    (∫ x, ∑ s : Bool, ∑ t : Bool, f s t x) =
      ∑ s : Bool, ∑ t : Bool, ∫ x, f s t x := by
  rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun t _ => hi s t))]
  exact Finset.sum_congr rfl fun s _ => integral_finsetSum _ (fun t _ => hi s t)

private theorem integrable_cosine_product (hA : Continuous A.uncurry)
    (hK : HasCompactSupport A.uncurry) (z : Y m) :
    Integrable (fun a : Y m × Y m => A a.1 a.2 * Real.cos ⟪a.2 - a.1, z⟫) :=
  (hA.mul (Real.continuous_cos.comp
    ((continuous_snd.sub continuous_fst).inner continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_right hK)

private theorem fluxCosineTransform_eq_product (hA : Continuous A.uncurry)
    (hK : HasCompactSupport A.uncurry) (z : Y m) :
    fluxCosineTransform A z = ∫ a : Y m × Y m, A a.1 a.2 * Real.cos ⟪a.2 - a.1, z⟫ :=
  (integral_prod _ (integrable_cosine_product hA hK z)).symm

theorem fluxCosineBundle_eq_transform (m : ℕ) (hw : Continuous w) (hb : Continuous b)
    (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0) :
    fluxCosineBundle m w b = fluxCosineTransform (fluxAmplitudeSum w b) := by
  funext z
  rw [fluxCosineTransform_eq_product (continuous_fluxAmplitudeSum hw hb hb0)
    (hasCompactSupport_fluxAmplitudeSum w b)]
  simp_rw [fluxAmplitudeSum, Finset.sum_mul]
  rw [integral_sum_sheets (fun s t (a : Y m × Y m) =>
    fluxAmplitude w b s t a.1 a.2 * Real.cos ⟪a.2 - a.1, z⟫) (fun s t =>
      integrable_cosine_product (continuous_fluxAmplitude hw hb hb0 s t)
        (hasCompactSupport_fluxAmplitude w b s t) z)]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
    fluxCosineTransform_eq_product (continuous_fluxAmplitude hw hb hb0 s t)
      (hasCompactSupport_fluxAmplitude w b s t) z

theorem halfSpaceFlux_eq_integral_fluxAmplitudeSum (m : ℕ) (hw : Continuous w)
    (hb : Continuous b) (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0)
    (heven : Function.Even b) :
    halfSpaceFlux m w b = (2 * Real.pi) ^ m * ∫ y : Y m, fluxAmplitudeSum w b y y := by
  have hi (s t : Bool) : Integrable (fun y : Y m => fluxAmplitude w b s t y y) := by
    apply ((continuous_fluxAmplitude hw hb hb0 s t).comp
      (continuous_id.prodMk continuous_id)).integrable_of_hasCompactSupport
    exact HasCompactSupport.intro (isCompact_closedBall (0 : Y m) 1) fun y hy =>
      fluxAmplitude_eq_zero w b s t (.inl (fun h => hy (Metric.ball_subset_closedBall h)))
  rw [halfSpaceFlux_eq_diagonal_sum m w heven]
  unfold fluxAmplitudeSum
  rw [integral_sum_sheets _ hi]
  simp_rw [integral_fluxAmplitude_diagonal]

/-- Inversion after the chart changes, assuming only continuity of the
profiles and integrability in the tangential variable of the total field.
Evenness is used solely for the diagonal reduction in `Gap.Flux`. -/
theorem halfSpaceFlux_eq_integral_fluxCosineBundle_of_integrable (m : ℕ)
    (hw : Continuous w) (hb : Continuous b) (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0)
    (heven : Function.Even b) (hi : Integrable (fluxCosineBundle m w b)) :
    halfSpaceFlux m w b = ∫ z, fluxCosineBundle m w b z := by
  rw [fluxCosineBundle_eq_transform m hw hb hb0] at hi ⊢
  exact (halfSpaceFlux_eq_integral_fluxAmplitudeSum m hw hb hb0 heven).trans
    (integral_fluxCosineTransform_of_integrable (continuous_fluxAmplitudeSum hw hb hb0)
      (hasCompactSupport_fluxAmplitudeSum w b) hi).symm

/-- For the smooth cutoffs of §4 the inversion step needs no separate
decay hypothesis. The upper radial cutoff and positivity of the profiles
play no role in this equality. -/
theorem halfSpaceFlux_eq_integral_fluxCosineBundle (m : ℕ)
    (hw : ContDiff ℝ ∞ w) (hb : ContDiff ℝ ∞ b)
    (hw0 : ∀ r : ℝ, 0 ≤ r → r < 1 → w r = 0)
    (hb0 : ∀ r : ℝ, |r| ≤ 1 / 16 → b r = 0) (heven : Function.Even b) :
    halfSpaceFlux m w b = ∫ z, fluxCosineBundle m w b z :=
  halfSpaceFlux_eq_integral_fluxCosineBundle_of_integrable m hw.continuous hb.continuous
    hb0 heven (integrable_fluxCosineBundle m hw hb hw0 hb0)

/-- The integral on each sheet can equivalently be taken over the two open
unit balls appearing in the chart formula. No regularity is needed for this
restriction, since the integrand is exactly zero off their product. -/
theorem fluxCosineTransform_fluxAmplitude_eq_ball (w b : ℝ → ℝ) (s t : Bool) (z : Y m) :
    fluxCosineTransform (fluxAmplitude w b s t) z =
      ∫ p in Metric.ball (0 : Y m) 1, ∫ q in Metric.ball (0 : Y m) 1,
        fluxAmplitude w b s t p q * Real.cos ⟪q - p, z⟫ := by
  have h (p : Y m) :
      (∫ q in Metric.ball (0 : Y m) 1, fluxAmplitude w b s t p q * Real.cos ⟪q - p, z⟫) =
        ∫ q, fluxAmplitude w b s t p q * Real.cos ⟪q - p, z⟫ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    rw [fluxAmplitude_eq_zero w b s t (.inr hq), zero_mul]
  simp_rw [h]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  simp [fluxAmplitude_eq_zero w b s t (.inl hp)]

/-- Rewriting lemma for the projected normal component computed by charts. -/
theorem fluxCosineBundle_eq_ball (w b : ℝ → ℝ) (z : Y m) :
    fluxCosineBundle m w b z =
      ∑ s : Bool, ∑ t : Bool,
        ∫ p in Metric.ball (0 : Y m) 1, ∫ q in Metric.ball (0 : Y m) 1,
          fluxAmplitude w b s t p q * Real.cos ⟪q - p, z⟫ := by
  simp only [fluxCosineBundle, fluxCosineTransform_fluxAmplitude_eq_ball]

end

end Gap
