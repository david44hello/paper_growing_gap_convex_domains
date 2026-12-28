-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ComplexConjugate

namespace Gap
noncomputable section

variable {d : ℕ}
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {μ : Measure (E d)}

namespace FourierWeight

/-- Positive frequency convention. The conjugate on the left of the
inner product gives the difference q − p in the kernel. -/
def χ (ξ p : E d) : ℂ := Complex.exp ((⟪p, ξ⟫ : ℂ) * Complex.I)

theorem norm_χ (ξ p : E d) : ‖χ ξ p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem continuous_χ (ξ : E d) : Continuous (χ ξ) := by unfold χ; fun_prop

theorem χ_sub (ξ p q : E d) : χ ξ (q - p) = star (χ ξ p) * χ ξ q := by
  change χ ξ (q - p) = conj (χ ξ p) * χ ξ q
  unfold χ
  rw [inner_sub_left, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

theorem memLp_mul (ξ : E d) (f : Lp ℂ 2 μ) : MemLp (fun p => χ ξ p * f p) 2 μ := by
  refine (Lp.memLp f).of_le (f := fun p => χ ξ p * f p)
    ((continuous_χ ξ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) ?_
  exact .of_forall fun p => by rw [norm_mul, norm_χ, one_mul]

def modulate (ξ : E d) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_mul ξ f).toLp _

theorem modulate_ae (ξ : E d) (f : Lp ℂ 2 μ) :
    ⇑(modulate ξ f) =ᵐ[μ] fun p => χ ξ p * f p :=
  (memLp_mul ξ f).coeFn_toLp

theorem undo (ξ : E d) (f : Lp ℂ 2 μ) : modulate (-ξ) (modulate ξ f) = f := by
  apply Lp.ext
  filter_upwards [modulate_ae (-ξ) (modulate ξ f), modulate_ae ξ f] with p hp hp'
  rw [hp, hp', ← mul_assoc]
  unfold χ
  rw [inner_neg_right, Complex.ofReal_neg, neg_mul, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

end FourierWeight

open FourierWeight

/-- Modulation is unitary on the whole L² space. No support or mass
condition on μ is needed for this construction. -/
def phase (μ : Measure (E d)) (ξ : E d) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := modulate ξ
  invFun := modulate (-ξ)
  left_inv := undo ξ
  right_inv f := by simpa only [neg_neg] using undo (-ξ) f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [modulate_ae ξ (f + g), Lp.coeFn_add f g, modulate_ae ξ f,
      modulate_ae ξ g, Lp.coeFn_add (modulate ξ f) (modulate ξ g)] with p h h' hf hg ha
    simp only [h, h', ha, Pi.add_apply, hf, hg, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [modulate_ae ξ (c • f), Lp.coeFn_smul c f, modulate_ae ξ f,
      Lp.coeFn_smul c (modulate ξ f)] with p h h' hf hs
    simp only [RingHom.id_apply, h, h', hs, Pi.smul_apply, hf, smul_eq_mul, mul_left_comm]
  norm_map' f := by
    change ‖modulate ξ f‖ = ‖f‖
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [modulate_ae ξ f] with p hp
    rw [hp, norm_mul, norm_χ, one_mul]

theorem phase_apply_ae (ξ : E d) (f : Lp ℂ 2 μ) :
    ⇑(phase μ ξ f) =ᵐ[μ] fun p => χ ξ p * f p :=
  modulate_ae ξ f

/-- Continuity of the matrix coefficients follows by domination by the
absolute value of the pointwise inner product before modulation. -/
theorem continuous_inner_phase (f g : Lp ℂ 2 μ) :
    Continuous fun ξ => inner ℂ (phase μ ξ f) g := by
  have h (ξ : E d) : inner ℂ (phase μ ξ f) g =
      ∫ p, inner ℂ (χ ξ p * f p) (g p) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [phase_apply_ae ξ f] with p hp
    rw [hp]
  simp_rw [h]
  refine continuous_of_dominated ?_ ?_ (L2.integrable_inner (𝕜 := ℂ) f g).norm ?_
  · exact fun ξ => (memLp_mul ξ f).aestronglyMeasurable.inner (Lp.aestronglyMeasurable g)
  · intro ξ
    exact .of_forall fun p => by simp only [RCLike.inner_apply, norm_mul, RCLike.norm_conj,
      norm_χ, one_mul, le_refl]
  · exact .of_forall fun p => by unfold χ; fun_prop

/-- Constant norm upgrades weak continuity to norm continuity. -/
theorem continuous_phase (f : Lp ℂ 2 μ) : Continuous fun ξ => phase μ ξ f := by
  refine continuous_iff_continuousAt.mpr fun η => ?_
  have h : Continuous fun ξ => ‖phase μ ξ f - phase μ η f‖ ^ 2 := by
    simp_rw [norm_sub_sq (𝕜 := ℂ), LinearIsometryEquiv.norm_map]
    exact (continuous_const.sub (continuous_const.mul
      (RCLike.continuous_re.comp (continuous_inner_phase f (phase μ η f))))).add continuous_const
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero] using
    (h.sqrt.tendsto η)

/-- The orbit field required in the Fourier trace test. -/
theorem phase_orbit (f : Lp ℂ 2 μ) :
    AEStronglyMeasurable (fun ξ => phase μ ξ f) volume :=
  (continuous_phase f).aestronglyMeasurable

section Inversion

open FourierTransform Real
open scoped ContDiff SchwartzMap

/-- The inverse Fourier representation required below is automatic for
a smooth compactly supported cutoff. Scaling the input to w by 2π
converts Mathlib's Fourier convention to angular frequency. -/
theorem exists_fourier_weight {w : E d → ℂ}
    (hs : HasCompactSupport w) (hd : ContDiff ℝ ∞ w) :
    ∃ W : E d → ℂ, Integrable W ∧
      ∀ h, w h = ∫ ξ, W ξ * Complex.exp ((⟪h, ξ⟫ : ℂ) * Complex.I) := by
  have hn : (2 * π : ℝ) ≠ 0 := by positivity
  have hscale : ContDiff ℝ ∞ (fun x : E d => (2 * π) • x) := by fun_prop
  have hd' : ContDiff ℝ ∞ (fun x => w ((2 * π) • x)) := hd.comp hscale
  let φ : 𝓢(E d, ℂ) := (hs.comp_smul hn).toSchwartzMap hd'
  let F : 𝓢(E d, ℂ) := 𝓕 φ
  refine ⟨fun ξ => F ξ, F.integrable, fun h => ?_⟩
  calc
    w h = φ ((2 * π)⁻¹ • h) := by
      change w h = w ((2 * π) • ((2 * π)⁻¹ • h))
      rw [smul_inv_smul₀ hn]
    _ = (𝓕⁻ F) ((2 * π)⁻¹ • h) := by unfold F; rw [fourierInv_fourier_eq]
    _ = _ := by
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      apply integral_congr_ae
      filter_upwards with ξ
      rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hn,
        one_mul, real_inner_comm, smul_eq_mul, mul_comm]

/-- The radial cutoff of Section 4 has an L¹ Fourier weight. Vanishing
near zero removes the singularity of the norm at the origin. Only the
values of the radial profile on nonnegative radii matter. -/
theorem exists_radial_fourier_weight {v : ℝ → ℝ} {r R : ℝ}
    (hd : ContDiff ℝ ∞ v) (hr : 0 < r)
    (hzero : ∀ t, 0 ≤ t → t < r → v t = 0)
    (hfar : ∀ t, R < t → v t = 0) :
    ∃ W : E d → ℂ, Integrable W ∧
      ∀ h : E d, (v ‖h‖ : ℂ) = ∫ ξ, W ξ * Complex.exp ((⟪h, ξ⟫ : ℂ) * Complex.I) := by
  apply exists_fourier_weight (w := fun h : E d => (v ‖h‖ : ℂ))
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hx (by simp [hfar ‖x‖ h])
  · have hv : ContDiff ℝ ∞ (fun h : E d => v ‖h‖) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x = 0
      · subst x
        have he : (fun h : E d => v ‖h‖) =ᶠ[𝓝 0] fun _ => 0 := by
          filter_upwards [Metric.ball_mem_nhds (0 : E d) hr] with y hy
          exact hzero ‖y‖ (norm_nonneg _) (by simpa using hy)
        exact contDiffAt_const.congr_of_eventuallyEq he
      · exact hd.contDiffAt.comp x (contDiffAt_norm ℝ hx)
    exact Complex.ofRealCLM.contDiff.comp hv

end Inversion

variable {A : E d → E d → ℂ} {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
  {w W : E d → ℂ}

namespace FourierWeight

/-- The exceptional set in the formula for T can depend on the argument
of T. We use it at just one fixed frequency at a time. -/
theorem phase_matrix_coeff
    (hT : ∀ u, ∀ᵐ p ∂μ, T u p = ∫ q, A p q * u q ∂μ)
    (f g : Lp ℂ 2 μ) (ξ : E d) :
    inner ℂ (phase μ ξ f) (T (phase μ ξ g)) =
      ∫ p, ∫ q, (star (f p) * g q * A p q) * χ ξ (q - p) ∂μ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [phase_apply_ae ξ f, hT (phase μ ξ g)] with p hp hTp
  rw [RCLike.inner_apply', hp, hTp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [phase_apply_ae ξ g] with q hq
  rw [hq, χ_sub]
  change star (χ ξ p * f p) * (A p q * (χ ξ q * g q)) = _
  rw [star_mul]
  ring

variable [IsFiniteMeasure μ]

/-- Fubini for the two directions as one variable and the Fourier
frequency as the other. Its absolute majorant is |B(p,q)| |W(ξ)|. -/
theorem integral_mul_weight {B : E d × E d → ℂ} (hB : Integrable B (μ.prod μ))
    (hW : Integrable W) (hw : ∀ h, w h = ∫ ξ, W ξ * χ ξ h) :
    (∫ p, ∫ q, B (p, q) * w (q - p) ∂μ ∂μ) =
      ∫ ξ, W ξ * ∫ p, ∫ q, B (p, q) * χ ξ (q - p) ∂μ ∂μ := by
  let F := fun t : (E d × E d) × E d =>
    (B t.1 * W t.2) * χ t.2 (t.1.2 - t.1.1)
  have hF : Integrable F ((μ.prod μ).prod volume) := by
    have hc : Continuous (fun t : (E d × E d) × E d => χ t.2 (t.1.2 - t.1.1)) := by
      unfold χ
      fun_prop
    exact (hB.mul_prod hW).mul_bdd hc.aestronglyMeasurable
      (.of_forall fun _ => (norm_χ _ _).le)
  have hχ (ξ : E d) : Integrable (fun t => B t * χ ξ (t.2 - t.1)) (μ.prod μ) :=
    hB.mul_bdd ((continuous_χ ξ).comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
      (.of_forall fun _ => (norm_χ _ _).le)
  calc
    _ = ∫ t, (∫ ξ, F (t, ξ)) ∂μ.prod μ := by
      rw [integral_prod _ hF.integral_prod_left]
      apply integral_congr_ae
      exact .of_forall fun p => integral_congr_ae (.of_forall fun q => by
        simp only [hw, F, mul_assoc, integral_const_mul])
    _ = ∫ ξ, ∫ t, F (t, ξ) ∂μ.prod μ := by
      rw [← integral_prod F hF, integral_prod_symm F hF]
    _ = _ := by
      apply integral_congr_ae
      refine .of_forall fun ξ => ?_
      trans W ξ * ∫ t, B t * χ ξ (t.2 - t.1) ∂μ.prod μ
      · rw [← integral_const_mul]
        apply integral_congr_ae
        exact .of_forall fun t => by dsimp [F]; ring
      · exact congrArg (W ξ * ·) (integral_prod _ (hχ ξ))

end FourierWeight

variable [IsFiniteMeasure μ]

/-- The matrix coefficient identity for an essentially bounded kernel on
a finite measure space. The kernel formula for T and the reconstruction
of w are separate inputs. No smoothness of w or reality of W is used. -/
theorem fourier_weight_pairing {C : ℝ}
    (hA : AEStronglyMeasurable (fun t : E d × E d => A t.1 t.2) (μ.prod μ))
    (hb : ∀ᵐ t ∂μ.prod μ, ‖A t.1 t.2‖ ≤ C)
    (hT : ∀ u, ∀ᵐ p ∂μ, T u p = ∫ q, A p q * u q ∂μ)
    (hW : Integrable W)
    (hw : ∀ h, w h = ∫ ξ, W ξ * Complex.exp ((⟪h, ξ⟫ : ℂ) * Complex.I))
    (f g : Lp ℂ 2 μ) :
    (∫ p, ∫ q, star (f p) * (w (q - p) * A p q) * g q ∂μ ∂μ) =
      ∫ ξ, W ξ * inner ℂ (phase μ ξ f) (T (phase μ ξ g)) := by
  have hf : Integrable (fun p => star (f p)) μ := by
    refine ((Lp.memLp f).integrable (by norm_num)).norm.mono'
      (Lp.aestronglyMeasurable f).star ?_
    exact .of_forall fun p => (norm_star (f p)).le
  have hg : Integrable (⇑g) μ := (Lp.memLp g).integrable (by norm_num)
  have hB := (hf.mul_prod hg).mul_bdd hA hb
  simp_rw [phase_matrix_coeff hT f g]
  refine Eq.trans ?_ (integral_mul_weight hB hW hw)
  apply integral_congr_ae
  refine .of_forall fun p => integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  ring

/-- Compactness supplies the bound and continuity supplies measurability
only where μ lives. Values of A away from the sphere can be arbitrary. -/
theorem fourier_weight_pairing_sphere
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (hA : ContinuousOn (fun t : E d × E d => A t.1 t.2)
      (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1))
    (hT : ∀ u, ∀ᵐ p ∂μ, T u p = ∫ q, A p q * u q ∂μ)
    (hW : Integrable W)
    (hw : ∀ h, w h = ∫ ξ, W ξ * Complex.exp ((⟪h, ξ⟫ : ℂ) * Complex.I))
    (f g : Lp ℂ 2 μ) :
    (∫ p, ∫ q, star (f p) * (w (q - p) * A p q) * g q ∂μ ∂μ) =
      ∫ ξ, W ξ * inner ℂ (phase μ ξ f) (T (phase μ ξ g)) := by
  let s := Metric.sphere (0 : E d) 1
  have hs : IsCompact s := isCompact_sphere _ _
  have hm : ∀ᵐ p ∂μ, p ∈ s := by simpa [s] using hμ
  have hprod : (μ.prod μ).restrict (s ×ˢ s) = μ.prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hm]
  obtain ⟨C, hC⟩ := (hs.prod hs).exists_bound_of_continuousOn hA
  refine fourier_weight_pairing (C := C) ?_ ?_ hT hW hw f g
  · rw [← hprod]
    exact hA.aestronglyMeasurable (hs.prod hs).measurableSet
  · rw [← hprod]
    filter_upwards [ae_restrict_mem (hs.prod hs).measurableSet] with t ht
    exact hC t ht

/-- Section 4, in the diagonal form used by the Fourier trace test.
For surface measure, use the unit norm property of almost every direction.
The weight W includes the normalization for the positive exponential. -/
theorem fourier_weight_diagonal
    (hμ : ∀ᵐ p ∂μ, ‖p‖ = 1)
    (hA : ContinuousOn (fun t : E d × E d => A t.1 t.2)
      (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1))
    (hT : ∀ u, ∀ᵐ p ∂μ, T u p = ∫ q, A p q * u q ∂μ)
    (hW : Integrable W)
    (hw : ∀ h, w h = ∫ ξ, W ξ * Complex.exp ((⟪h, ξ⟫ : ℂ) * Complex.I))
    (f : Lp ℂ 2 μ) :
    (∫ p, ∫ q, star (f p) * (w (q - p) * A p q) * f q ∂μ ∂μ) =
      ∫ ξ, W ξ * inner ℂ (phase μ ξ f) (T (phase μ ξ f)) :=
  fourier_weight_pairing_sphere hμ hA hT hW hw f f

end
end Gap
