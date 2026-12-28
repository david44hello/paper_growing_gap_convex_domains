-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

/-!
# Translations of zero-extended Dirichlet modes (Section 5)

Mathlib uses cycles per unit length. The Fourier symbol of a directional
derivative is therefore `2π i ⟪ξ,v⟫`. All Fourier transforms of L² classes
below are the unitary L² transform, so no L¹ hypothesis is needed.

* `translation_of_fourier_energy` uses an integrable Fourier energy density.
  `translation_of_fourier_lintegral` bundles finiteness into a single bound.
* `fourier_energy_of_weak_gradient` derives the energy identity from compact
  test identities, giving `translation_of_weak_gradient`.
* `translation_of_dirichlet_mode` applies the result on a smooth core and
  passes to a normalized eigenvector in the completed real form domain.
-/

@[expose] public section
noncomputable section

open MeasureTheory FourierTransform Filter Topology Real
open scoped RealInnerProductSpace SchwartzMap ContDiff

namespace Gap

section Translation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem phase_chord_le (z ξ : X) :
    ‖1 - (Real.fourierChar ⟪-z, ξ⟫ : ℂ)‖ ≤ 2 * π * (‖z‖ * ‖ξ‖) := by
  rw [norm_sub_rev, Real.fourierChar_apply, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * π by positivity)]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_inner_le_norm (𝕜 := ℝ) (-z) ξ) (by positivity)

/-- Translation on the physical side becomes multiplication by a phase on
the Fourier side. The Schwartz formula passes to L² by simultaneous a.e.
convergence along a subsequence. -/
theorem fourier_translate_L2 (f : Lp ℂ 2 (volume : Measure X)) (z : X) :
    ∀ᵐ ξ : X ∂volume, 𝓕 (Lp.compMeasurePreserving (· - z)
      (measurePreserving_sub_right volume z) f) ξ =
      (Real.fourierChar ⟪-z, ξ⟫ : ℂ) * 𝓕 f ξ := by
  let T := (Lp.compMeasurePreserving (· - z) (measurePreserving_sub_right volume z) :
    Lp ℂ 2 (volume : Measure X) →+ Lp ℂ 2 (volume : Measure X))
  let a := fun ξ => (Real.fourierChar ⟪-z, ξ⟫ : ℂ)
  let P := fun g : Lp ℂ 2 (volume : Measure X) => ∀ᵐ ξ : X ∂volume, 𝓕 (T g) ξ = a ξ * 𝓕 g ξ
  apply DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · apply IsSeqClosed.isClosed
    intro g u hg hu
    have hT : Continuous T :=
      (Lp.isometry_compMeasurePreserving (measurePreserving_sub_right volume z)).continuous
    have hF : Continuous (𝓕 : Lp ℂ 2 (volume : Measure X) → Lp ℂ 2 (volume : Measure X)) :=
      continuous_fourier
    obtain ⟨n, hn, hn'⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((hF.comp hT).continuousAt.tendsto.comp hu)).exists_seq_tendsto_ae
    obtain ⟨m, hm, hm'⟩ := (tendstoInMeasure_of_tendsto_Lp
      (hF.continuousAt.tendsto.comp (hu.comp hn.tendsto_atTop))).exists_seq_tendsto_ae
    have hall : ∀ᵐ ξ : X ∂volume, ∀ k, 𝓕 (T (g k)) ξ = a ξ * 𝓕 (g k) ξ :=
      ae_all_iff.mpr hg
    filter_upwards [hn', hm', hall] with ξ hξ hξ' he
    apply tendsto_nhds_unique (hξ.comp hm.tendsto_atTop)
    exact ((tendsto_const_nhds (x := a ξ)).mul hξ').congr (fun k => (he (n (m k))).symm)
  · intro g
    change ∀ᵐ ξ : X ∂volume, 𝓕 (T (g.toLp 2 volume)) ξ = a ξ * 𝓕 (g.toLp 2 volume) ξ
    let g' := g.compSubConstCLM ℂ z
    have ht : T (g.toLp 2 volume) = g'.toLp 2 volume := by
      rw [SchwartzMap.toLp_of_ne_zero _ (by norm_num),
        SchwartzMap.toLp_of_ne_zero _ (by norm_num)]
      rfl
    rw [ht, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    filter_upwards [(𝓕 g').coeFn_toLp (p := 2) (by norm_num),
      (𝓕 g).coeFn_toLp (p := 2) (by norm_num)] with ξ h₁ h₂
    rw [h₁, h₂]
    have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (innerₗ X) (g : X → ℂ) (-z)) ξ
    simp only [← sub_eq_add_neg, Circle.smul_def, smul_eq_mul] at h
    exact h

private theorem translate_integral_sq (f : Lp ℂ 2 (volume : Measure X)) :
    (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal] at h
  exact RCLike.ofReal_injective h.symm

/-- The translation estimate for an arbitrary L² function of finite Fourier
energy. Integrability is explicit because a divergent real Bochner integral
is assigned the value zero. -/
theorem translation_of_fourier_energy {u : X → ℂ} (hu : MemLp u 2 volume) {lam : ℝ}
    (hi : Integrable (fun ξ : X => (2 * π)^2 * ‖ξ‖^2 * ‖𝓕 (hu.toLp u) ξ‖^2))
    (he : (∫ ξ : X, (2 * π)^2 * ‖ξ‖^2 * ‖𝓕 (hu.toLp u) ξ‖^2) ≤ lam) (z : X) :
    lpNorm (fun x => u x - u (x - z)) 2 volume ≤ ‖z‖ * Real.sqrt lam := by
  let f := hu.toLp u
  let v := Lp.compMeasurePreserving (· - z) (measurePreserving_sub_right volume z) f
  have hs : MemLp (fun x => u x - u (x - z)) 2 volume :=
    hu.sub (hu.comp_measurePreserving (measurePreserving_sub_right volume z))
  have hnorm : lpNorm (fun x => u x - u (x - z)) 2 volume = ‖f - v‖ := by
    rw [← toReal_eLpNorm, ← Lp.norm_toLp _ hs]
    rfl
  have hlam : 0 ≤ lam := by
    refine le_trans ?_ he
    exact integral_nonneg (fun ξ => by positivity)
  rw [hnorm, ← Lp.norm_fourier_eq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hlam, ← translate_integral_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg ‖z‖))
  rw [← integral_const_mul]
  refine integral_mono_ae (Lp.memLp (𝓕 (f - v))).norm.integrable_sq (hi.const_mul _) ?_
  rw [fourier_sub]
  filter_upwards [Lp.coeFn_sub (𝓕 f) (𝓕 v), fourier_translate_L2 f z] with ξ hξ hv
  change 𝓕 v ξ = _ at hv
  rw [hξ, Pi.sub_apply, hv, ← one_sub_mul, norm_mul]
  calc
    _ ≤ (2 * π * (‖z‖ * ‖ξ‖) * ‖𝓕 f ξ‖)^2 := by gcongr; exact phase_chord_le z ξ
    _ = _ := by dsimp [f]; ring

/-- A single finite upper bound in the extended nonnegative reals both
excludes divergent energy and controls the translation. -/
theorem translation_of_fourier_lintegral {u : X → ℂ} (hu : MemLp u 2 volume) {lam : ℝ}
    (he : (∫⁻ ξ : X, ENNReal.ofReal ((2 * π)^2 * ‖ξ‖^2 * ‖𝓕 (hu.toLp u) ξ‖^2)) ≤
      ENNReal.ofReal lam) (z : X) :
    lpNorm (fun x => u x - u (x - z)) 2 volume ≤ ‖z‖ * Real.sqrt lam := by
  let e := fun ξ : X => (2 * π)^2 * ‖ξ‖^2 * ‖𝓕 (hu.toLp u) ξ‖^2
  have hn : 0 ≤ᵐ[volume] e := .of_forall (fun ξ => by change 0 ≤ e ξ; unfold e; positivity)
  have hm : AEStronglyMeasurable e volume := by
    have hc : Continuous (fun ξ : X => (2 * π)^2 * ‖ξ‖^2) := by fun_prop
    exact hc.aestronglyMeasurable.mul ((Lp.memLp (𝓕 (hu.toLp u))).norm.aestronglyMeasurable.pow 2)
  have hi : Integrable e volume :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩
  have hb : (∫ ξ, e ξ) ≤ (ENNReal.ofReal lam).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae hn hm]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  have hs : Real.sqrt (ENNReal.ofReal lam).toReal = Real.sqrt lam := by
    rcases le_total 0 lam with h | h
    · rw [ENNReal.toReal_ofReal h]
    · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, Real.sqrt_zero,
        Real.sqrt_eq_zero_of_nonpos h]
  rw [← hs]
  exact translation_of_fourier_energy hu hi hb z

open LineDeriv

/-- The compact test identity for weak differentiation on the ambient space,
using the bilinear distribution pairing. The L² assumptions on `u` and `v`
are supplied separately. For Dirichlet data both are extended by zero. -/
def WeakDirection (u v : X → ℂ) (a : X) : Prop :=
  ∀ φ : X → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, u x * fderiv ℝ φ x a) = -(∫ x, v x * φ x)

private theorem WeakDirection.tempered {u v : X → ℂ} {a : X}
    (hw : WeakDirection u v a) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ∂_{a} (hu.toLp u : 𝓢'(X, ℂ)) = (hv.toLp v : 𝓢'(X, ℂ)) := by
  apply DFunLike.coe_injective
  apply Continuous.ext_on SchwartzMap.dense_hasCompactSupport
    (map_continuous _) (map_continuous _)
  intro φ hc
  rw [TemperedDistribution.lineDerivOp_apply_apply, map_neg,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  calc
    _ = -(∫ x, u x * fderiv ℝ φ x a) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hx, smul_eq_mul, mul_comm]
    _ = ∫ x, v x * φ x := by rw [hw φ (φ.smooth ⊤) hc, neg_neg]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hv.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul, mul_comm]

private theorem multiplier_ae {m : X → ℂ} (hm : m.HasTemperateGrowth)
    (f g : Lp ℂ 2 (volume : Measure X))
    (h : TemperedDistribution.smulLeftCLM ℂ m (f : 𝓢'(X, ℂ)) = (g : 𝓢'(X, ℂ))) :
    ∀ᵐ x : X ∂volume, m x * f x = g x := by
  have hi : LocallyIntegrable (fun x => m x * f x) volume :=
    LocallyIntegrable.continuous_mul hm.1.continuous ((Lp.memLp f).locallyIntegrable (by norm_num))
  apply ae_eq_of_integral_contDiff_smul_eq hi ((Lp.memLp g).locallyIntegrable (by norm_num))
  intro ψ hψ hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hc.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  calc
    _ = TemperedDistribution.smulLeftCLM ℂ m (f : 𝓢'(X, ℂ)) (hc'.toSchwartzMap hd) := by
      rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards with x
      simp [hm, smul_eq_mul, ← Complex.coe_smul, mul_assoc, mul_left_comm]
    _ = _ := by rw [h]; simp

/-- The L² Fourier transform of a weak derivative. Compact tests suffice
because they are dense in the Schwartz topology. -/
theorem WeakDirection.fourier_ae {u v : X → ℂ} {a : X}
    (hw : WeakDirection u v a) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ∀ᵐ ξ : X ∂volume, 𝓕 (hv.toLp v) ξ =
      (2 * π * Complex.I) * (⟪ξ, a⟫ : ℂ) * 𝓕 (hu.toLp u) ξ := by
  let c : ℂ := 2 * π * Complex.I
  let m := fun ξ : X => (⟪ξ, a⟫ : ℂ)
  have hm : m.HasTemperateGrowth := by unfold m; fun_prop
  have hcm : (c • m).HasTemperateGrowth := by fun_prop
  have hf := congrArg (fun w : 𝓢'(X, ℂ) => 𝓕 w) (hw.tempered hu hv)
  rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq] at hf
  have he : TemperedDistribution.smulLeftCLM ℂ (c • m)
      (Lp.toTemperedDistribution (𝓕 (hu.toLp u))) = Lp.toTemperedDistribution (𝓕 (hv.toLp v)) := by
    rw [TemperedDistribution.smulLeftCLM_smul hm]
    exact hf
  filter_upwards [multiplier_ae hcm _ _ he] with ξ hξ
  exact hξ.symm

end Translation

section Energy

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Plancherel for the gradient of a complex function. Each directional
identity is tested on the whole space, including across any boundary of
the original domain. No bound on the Fourier energy is an input. -/
theorem fourier_energy_of_weak_gradient {u : E → ℂ} {g : Fin d → E → ℂ}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ i, WeakDirection u (g i) (EuclideanSpace.single i 1)) :
    Integrable (fun ξ : E => (2 * π)^2 * ‖ξ‖^2 * ‖𝓕 (hu.toLp u) ξ‖^2) ∧
    (∫ ξ : E, (2 * π)^2 * ‖ξ‖^2 * ‖𝓕 (hu.toLp u) ξ‖^2) =
      ∫ x, ∑ i, ‖g i x‖^2 := by
  let G := fun i => (hg i).toLp (g i)
  have he : (fun ξ : E => (2 * π)^2 * ‖ξ‖^2 * ‖𝓕 (hu.toLp u) ξ‖^2) =ᵐ[volume]
      (fun ξ => ∑ i, ‖𝓕 (G i) ξ‖^2) := by
    filter_upwards [ae_all_iff.mpr (fun i => (hw i).fourier_ae hu (hg i))] with ξ hξ
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [G]
    rw [hξ i, EuclideanSpace.inner_single_right]
    simp [mul_pow, Real.norm_of_nonneg Real.pi_pos.le]
  have hi (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun ξ => ‖𝓕 (G i) ξ‖^2) := (Lp.memLp (𝓕 (G i))).norm.integrable_sq
  refine ⟨(integrable_finsetSum _ hi).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum _ hi,
    integral_finsetSum _ (fun i _ => (hg i).norm.integrable_sq)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [translate_integral_sq, Lp.norm_fourier_eq, ← translate_integral_sq]
  exact integral_congr_ae ((hg i).coeFn_toLp.mono fun _ hx => by dsimp [G]; rw [hx])

/-- Section 5 for a zero extension with L² weak derivatives. For a normalized
Dirichlet mode, the last hypothesis follows by testing its weak eigenvalue
equation on the mode itself. The estimate holds for every displacement. -/
theorem translation_of_weak_gradient {u : E → ℂ} {g : Fin d → E → ℂ} {lam : ℝ}
    (hu : MemLp u 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : ∀ i, WeakDirection u (g i) (EuclideanSpace.single i 1))
    (he : (∫ x, ∑ i, ‖g i x‖^2) ≤ lam) (z : E) :
    lpNorm (fun x => u x - u (x - z)) 2 volume ≤ ‖z‖ * Real.sqrt lam := by
  obtain ⟨hi, h⟩ := fourier_energy_of_weak_gradient hu hg hw
  exact translation_of_fourier_energy hu hi (h.le.trans he) z

/-- The real test-function energy in the Dirichlet variational definition
uses ordinary coordinate derivatives, with no factor of `2π`. -/
theorem translation_of_smooth_compact {φ : E → ℝ}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : E) :
    lpNorm (fun x => (φ x : ℂ) - (φ (x - z) : ℂ)) 2 volume ≤
      ‖z‖ * Real.sqrt (∫ x, ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i 1))^2) := by
  let u := Complex.ofRealCLM ∘ φ
  have hu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hcu : HasCompactSupport u := hc.comp_left rfl
  let e := fun i : Fin d => (EuclideanSpace.single i (1 : ℝ) : E)
  let g := fun (i : Fin d) (x : E) => fderiv ℝ u x (e i)
  have hg (i) : MemLp (g i) 2 volume :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcu.fderiv_apply ℝ (e i))
  have hw (i) : WeakDirection u (g i) (e i) := by
    intro ψ hψ hψc
    have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ := volume)
      (hcu.toSchwartzMap hu) (hψc.toSchwartzMap hψ) (e i)
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv] at h
    exact h
  refine translation_of_weak_gradient (hu.continuous.memLp_of_hasCompactSupport hcu)
    hg hw ?_ z
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [g, u, e]
  rw [fderiv_comp x Complex.ofRealCLM.differentiableAt
    (hd.differentiable (by simp) x), ContinuousLinearMap.fderiv]
  simp

private theorem lpNorm_complex_translate {u : E → ℂ} {f : Lp ℝ 2 (volume : Measure E)}
    (h : u =ᵐ[volume] (fun x => (f x : ℂ))) (z : E) :
    lpNorm (fun x => u x - u (x - z)) 2 volume =
      ‖f - Lp.compMeasurePreserving (· - z) (measurePreserving_sub_right volume z) f‖ := by
  have hp := measurePreserving_sub_right volume z
  let v := Lp.compMeasurePreserving (· - z) hp f
  have he : (fun x => u x - u (x - z)) =ᵐ[volume] (fun x => ((f - v) x : ℂ)) := by
    filter_upwards [h, hp.quasiMeasurePreserving.ae_eq_comp h, Lp.coeFn_sub f v,
      Lp.coeFn_compMeasurePreserving f hp] with x hx hx' hs hv
    change v x = f (x - z) at hv
    change u (x - z) = (f (x - z) : ℂ) at hx'
    rw [hx, hx', hs, Pi.sub_apply, hv, Complex.ofReal_sub]
  rw [← toReal_eLpNorm, eLpNorm_congr_ae he, Lp.norm_def]
  apply congrArg ENNReal.toReal
  have hm := (Lp.memLp (f - v)).aestronglyMeasurable
  exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hm) hm
    (.of_forall fun _ => Complex.norm_real _)

/-- Transfer the smooth estimate to a real completed form. Here `J` is its
ambient L² value map, `Q` its energy form and `core` a dense family of
smooth compact tests. The measure equality allows the value map to use
the Euclidean Riemannian volume before identification with Lebesgue measure. -/
theorem translation_of_dirichlet_form
    {H A : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure E} (hμ : μ = volume)
    (J : H →L[ℝ] Lp ℝ 2 μ) (Q : H →L[ℝ] H →L[ℝ] ℝ)
    {core : A → H} (hdense : DenseRange core)
    (htest : ∀ a, ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (J (core a) : E → ℝ) =ᵐ[μ] φ ∧
      (∫ x, ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i 1))^2) =
        Q (core a) (core a))
    (w : H) {u : E → ℂ} (hrep : u =ᵐ[volume] (fun x => (J w x : ℂ))) (z : E) :
    lpNorm (fun x => u x - u (x - z)) 2 volume ≤ ‖z‖ * Real.sqrt (Q w w) := by
  subst μ
  rw [lpNorm_complex_translate hrep]
  let T := (Lp.compMeasurePreserving (· - z) (measurePreserving_sub_right volume z) :
    Lp ℝ 2 (volume : Measure E) →+ Lp ℝ 2 (volume : Measure E))
  have hT : Continuous T :=
    (Lp.isometry_compMeasurePreserving (measurePreserving_sub_right volume z)).continuous
  refine hdense.induction_on (p := fun y => ‖J y - T (J y)‖ ≤ ‖z‖ * Real.sqrt (Q y y)) w ?_ ?_
  · exact isClosed_le (J.continuous.sub (hT.comp J.continuous)).norm
      (continuous_const.mul (Q.continuous.clm_apply continuous_id).sqrt)
  intro a
  obtain ⟨φ, hd, hc, he, hQ⟩ := htest a
  have h := translation_of_smooth_compact hd hc z
  have he' : (fun x => (φ x : ℂ)) =ᵐ[volume] (fun x => (J (core a) x : ℂ)) :=
    he.symm.mono fun _ hx => congrArg Complex.ofReal hx
  rw [lpNorm_complex_translate he' z, hQ] at h
  exact h

private theorem exists_zero_extension_L2 {U : Set E} (hU : MeasurableSet U) :
    ∃ T : Lp ℝ 2 (volume.restrict U) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure E),
      ∀ f, (T f : E → ℝ) =ᵐ[volume] U.indicator (f : E → ℝ) := by
  have hm (f : Lp ℝ 2 (volume.restrict U)) : MemLp (U.indicator (f : E → ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr (Lp.memLp f)
  let T := fun f => (hm f).toLp _
  have ht (f) : (T f : E → ℝ) =ᵐ[volume] U.indicator (f : E → ℝ) := (hm f).coeFn_toLp
  refine ⟨{ toFun := T, map_add' := ?_, map_smul' := ?_, norm_map' := ?_ }, ht⟩
  · intro f g
    apply Lp.ext
    refine (ht _).trans (((ae_eq_restrict_iff_indicator_ae_eq hU).mp (Lp.coeFn_add f g)).trans ?_)
    filter_upwards [ht f, ht g, Lp.coeFn_add (T f) (T g)] with x hf hg hfg
    rw [hfg, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ U <;> simp [hx]
  · intro c f
    apply Lp.ext
    refine (ht _).trans (((ae_eq_restrict_iff_indicator_ae_eq hU).mp (Lp.coeFn_smul c f)).trans ?_)
    filter_upwards [ht f, Lp.coeFn_smul c (T f)] with x hf hcf
    rw [RingHom.id_apply, hcf, Pi.smul_apply, hf]
    by_cases hx : x ∈ U <;> simp [hx]
  · intro f
    change ‖(hm f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet, Lp.norm_def]

/-- A normalized eigenvector of the completed Dirichlet form. The inputs are
the restricted value map `J`, energy form `Q`, their values on a dense smooth
core, and the normalized weak eigenpair `(w, b)`. The representative `u` is
the complex-valued zero extension of `b`. Testing with `w` supplies the exact
energy, so no gradient estimate or Fourier hypothesis on the mode is needed.

For the HeatDomain construction, use `DomainH10.toLpRestrict` and
`DomainH10.dirichletForm` with `HeatDomain.embedTests_dense`. The two
identifications on the core are `DomainH10.toLpRestrict_ofSmoothCompact_ae_eq`
and `HeatDomain.energy_embed`. -/
theorem translation_of_dirichlet_mode
    {H A : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set E} (hU : MeasurableSet U) {μ : Measure E} (hμ : μ = volume.restrict U)
    (J : H →L[ℝ] Lp ℝ 2 μ) (Q : H →L[ℝ] H →L[ℝ] ℝ)
    {core : A → H} (hdense : DenseRange core)
    (htest : ∀ a, ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧
      (J (core a) : E → ℝ) =ᵐ[μ] φ ∧
      (∫ x, ∑ i : Fin d, (fderiv ℝ φ x (EuclideanSpace.single i 1))^2) =
        Q (core a) (core a))
    (w : H) {b : Lp ℝ 2 μ} {lam : ℝ} (hj : J w = b) (hb : ‖b‖ = 1)
    (hweak : ∀ v, Q w v = lam * ⟪b, J v⟫)
    {u : E → ℂ} (hrep : u =ᵐ[volume] U.indicator (fun x => (b x : ℂ))) (z : E) :
    lpNorm (fun x => u x - u (x - z)) 2 volume ≤ ‖z‖ * Real.sqrt lam := by
  subst μ
  have henergy : Q w w = lam := by
    rw [hweak, hj, real_inner_self_eq_norm_sq, hb, one_pow, mul_one]
  obtain ⟨T, ht⟩ := exists_zero_extension_L2 hU
  rw [← henergy]
  refine translation_of_dirichlet_form rfl (T.toContinuousLinearMap.comp J) Q hdense ?_ w ?_ z
  · intro a
    obtain ⟨φ, hd, hc, hs, he, hQ⟩ := htest a
    refine ⟨φ, hd, hc, (ht _).trans (((ae_eq_restrict_iff_indicator_ae_eq hU).mp he).trans ?_), hQ⟩
    filter_upwards with x
    by_cases hx : x ∈ U
    · exact Set.indicator_of_mem hx φ
    · rw [Set.indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))).symm
  · refine hrep.trans ?_
    change U.indicator (fun x => (b x : ℂ)) =ᵐ[volume] (fun x => (T (J w) x : ℂ))
    rw [hj]
    filter_upwards [ht b] with x hx
    rw [hx]
    by_cases h : x ∈ U <;> simp [h]

end Energy

end Gap
