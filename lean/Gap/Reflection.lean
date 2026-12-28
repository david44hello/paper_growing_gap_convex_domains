-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Gap.Analysis

/-!
# The normal factor in the short-chord estimate

Fix the normal `n` and write `L z` for the paper's `L(z,n)`. The geometric
argument takes differentiability and separate decay estimates for the value
and the Fréchet derivative as inputs. No dimension or compactness assumption
is needed for this step. The power `m` is a natural number, including zero.

For the real scalar double integral we prove the required oddness by
simultaneous reflection in both integration variables. The measure may be
any reflection-invariant measure on the ambient space. This includes
Hausdorff measure restricted to the unit sphere, and the pushforward of
Mathlib's polar-coordinate measure `volume.toSphere`.

For continuous profiles and a finite measure carried by the unit sphere
in finite dimension, swapping the variables cancels the imaginary parts.
Differentiation under the integral yields an explicit derivative and identifies
the scalar kernel with minus the divergence of the real vector field.
Nonstationary phase estimates are inputs.
-/

@[expose] public section

namespace Gap

open scoped InnerProductSpace
open MeasureTheory

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n θ : E} {t C : ℝ} {m : ℕ} {L : E → ℝ}

/-- Reflection fixing the hyperplane perpendicular to `n`. -/
def normalReflection (n : E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ n)ᗮ.reflection

/-- Reflection oddness forces vanishing at every fixed point. -/
theorem zero_on_perp_of_reflection_odd
    (hodd : ∀ z, L (normalReflection n z) = -L z) (z : E) (hz : ⟪n, z⟫_ℝ = 0) :
    L z = 0 := by
  have hfix : normalReflection n z = z :=
    Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz)
  have h := hodd z
  rw [hfix] at h
  linarith

/-- The foot on the normal hyperplane, for a unit normal. -/
def normalFoot (n z : E) : E := z - ⟪n, z⟫_ℝ • n

theorem normalFoot_perp (hn : ‖n‖ = 1) (z : E) : ⟪n, normalFoot n z⟫_ℝ = 0 := by
  simp [normalFoot, inner_sub_right, real_inner_smul_right, hn]

theorem norm_sub_normalFoot_smul (hn : ‖n‖ = 1) (θ : E) (ht : 0 ≤ t) :
    ‖t • θ - normalFoot n (t • θ)‖ = t * |⟪n, θ⟫_ℝ| := by
  rw [normalFoot, sub_sub_cancel, norm_smul, hn, mul_one, Real.norm_eq_abs,
    real_inner_smul_right, abs_mul, abs_of_nonneg ht]

/-- In the nearly tangent directions the entire segment from the ray point
to its foot lies outside the open ball of radius `t/2`. -/
theorem half_le_norm_on_normal_segment (hn : ‖n‖ = 1) (hθ : ‖θ‖ = 1) (ht : 0 ≤ t)
    (hsmall : |⟪n, θ⟫_ℝ| ≤ 1 / 2) {z : E}
    (hz : z ∈ segment ℝ (t • θ) (normalFoot n (t • θ))) : t / 2 ≤ ‖z‖ := by
  have hdist := norm_sub_le_of_mem_segment hz
  rw [norm_sub_rev z, norm_sub_rev (normalFoot n (t • θ)),
    norm_sub_normalFoot_smul hn θ ht] at hdist
  have htri := norm_sub_norm_le (t • θ) z
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hθ, mul_one] at htri
  linarith [mul_le_mul_of_nonneg_left hsmall ht]

/-! ## Decay on a ray -/

private theorem decay_at_half_radius {r : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hr : t / 2 ≤ r) (k : ℕ) :
    C / (1 + r) ^ k ≤ 2 ^ k * C / (1 + t) ^ k := by
  have hr₀ : 0 ≤ r := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    C * (1 + t) ^ k ≤ C * (2 * (1 + r)) ^ k := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hC
    _ = 2 ^ k * C * (1 + r) ^ k := by rw [mul_pow]; ring

/-- Near tangency only the derivative estimate is used. The normal
displacement costs one power of `1+t` and supplies the angular factor. -/
theorem angular_decay_near_perp (hn : ‖n‖ = 1) (hθ : ‖θ‖ = 1) (ht : 0 ≤ t)
    (hsmall : |⟪n, θ⟫_ℝ| ≤ 1 / 2) (hzero : ∀ z, ⟪n, z⟫_ℝ = 0 → L z = 0)
    (hdiff : Differentiable ℝ L)
    (hderiv : ∀ z, ‖fderiv ℝ L z‖ ≤ C / (1 + ‖z‖) ^ (m + 1)) :
    |L (t • θ)| ≤ 2 ^ (m + 1) * C * |⟪n, θ⟫_ℝ| / (1 + t) ^ m := by
  have hC : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (hderiv 0)
  have hbound : ∀ z ∈ segment ℝ (t • θ) (normalFoot n (t • θ)),
      ‖fderiv ℝ L z‖ ≤ 2 ^ (m + 1) * C / (1 + t) ^ (m + 1) :=
    fun z hz => (hderiv z).trans (decay_at_half_radius hC ht
      (half_le_norm_on_normal_segment hn hθ ht hsmall hz) (m + 1))
  have hmv := (convex_segment (t • θ) (normalFoot n (t • θ))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) hbound (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  rw [hzero _ (normalFoot_perp hn _), sub_zero, Real.norm_eq_abs,
    norm_sub_normalFoot_smul hn θ ht] at hmv
  refine hmv.trans ?_
  calc
    _ ≤ 2 ^ (m + 1) * C / (1 + t) ^ (m + 1) * ((1 + t) * |⟪n, θ⟫_ℝ|) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (by positivity)
    _ = _ := by
      rw [pow_succ (1 + t)]
      have hp : 0 < 1 + t := by positivity
      field_simp

/-- Quantitative angular decay from vanishing on the hyperplane. Outside
the nearly tangent directions the value estimate alone suffices. -/
theorem angular_decay_of_zero_on_perp (hn : ‖n‖ = 1) (hθ : ‖θ‖ = 1) (ht : 0 ≤ t)
    (hzero : ∀ z, ⟪n, z⟫_ℝ = 0 → L z = 0) (hdiff : Differentiable ℝ L)
    (hvalue : ∀ z, |L z| ≤ C / (1 + ‖z‖) ^ (m + 1))
    (hderiv : ∀ z, ‖fderiv ℝ L z‖ ≤ C / (1 + ‖z‖) ^ (m + 1)) :
    |L (t • θ)| ≤ 2 ^ (m + 1) * C * |⟪n, θ⟫_ℝ| / (1 + t) ^ m := by
  by_cases hsmall : |⟪n, θ⟫_ℝ| ≤ 1 / 2
  · exact angular_decay_near_perp hn hθ ht hsmall hzero hdiff hderiv
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hvalue 0)
  have hpow : (2 : ℝ) ≤ 2 ^ (m + 1) := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (show 1 ≤ m + 1 by omega)
  have hlarge : 1 ≤ 2 ^ (m + 1) * |⟪n, θ⟫_ℝ| :=
    le_trans (by linarith) (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
  have hval := hvalue (t • θ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hθ, mul_one] at hval
  refine hval.trans ?_
  calc
    C / (1 + t) ^ (m + 1) ≤ C / (1 + t) ^ m :=
      div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ m))
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa [mul_left_comm, mul_assoc, mul_comm] using mul_le_mul_of_nonneg_left hlarge hC

/-- Section 4 of the paper. The output constant is `2^(m+1) * C`, uniform
in the normal, direction and radius whenever the two input bounds are. -/
theorem angular_decay_of_reflection_odd (hn : ‖n‖ = 1) (hθ : ‖θ‖ = 1) (ht : 0 < t)
    (hodd : ∀ z, L (normalReflection n z) = -L z) (hdiff : Differentiable ℝ L)
    (hvalue : ∀ z, |L z| ≤ C / (1 + ‖z‖) ^ (m + 1))
    (hderiv : ∀ z, ‖fderiv ℝ L z‖ ≤ C / (1 + ‖z‖) ^ (m + 1)) :
    |L (t • θ)| ≤ 2 ^ (m + 1) * C * |⟪n, θ⟫_ℝ| / (1 + t) ^ m :=
  angular_decay_of_zero_on_perp hn hθ ht.le (zero_on_perp_of_reflection_odd hodd)
    hdiff hvalue hderiv

/-! ## Simultaneous reflection in the two sphere variables -/

theorem inner_normalReflection_normal (n x : E) :
    ⟪normalReflection n x, n⟫_ℝ = -⟪x, n⟫_ℝ := by
  rw [LinearIsometryEquiv.inner_map_eq_flip]
  change ⟪x, (ℝ ∙ n)ᗮ.reflection n⟫_ℝ = _
  rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_right]

/-- Scalar coefficient of the vector `q-p` in §4, with radial profile `w`. -/
def pairingFieldAmplitude (w b : ℝ → ℝ) (n p q : E) : ℝ :=
  let h := q - p
  w ‖h‖ * ⟪h, n⟫_ℝ * b ⟪p, n⟫_ℝ * b ⟪q, n⟫_ℝ / 4

/-- The trace of the rank-one derivative contributes the squared chord length. -/
def pairingAmplitude (w b : ℝ → ℝ) (n p q : E) : ℝ :=
  pairingFieldAmplitude w b n p q * ‖q - p‖ ^ 2

/-- The real scalar integrand in §4 after taking the negative divergence.
The sign is positive since the real part of `-i exp(i s)` is `sin s`. -/
def pairingIntegrand (w b : ℝ → ℝ) (n z p q : E) : ℝ :=
  pairingAmplitude w b n p q * Real.sin ⟪q - p, z⟫_ℝ

variable {w b : ℝ → ℝ}

/-- The phase and both cutoffs are unchanged. Exactly the factor
`⟪q-p,n⟫` changes sign. -/
theorem pairingIntegrand_reflection (w : ℝ → ℝ) (hb : Function.Even b)
    (n z p q : E) :
    pairingIntegrand w b n (normalReflection n z) (normalReflection n p)
      (normalReflection n q) = -pairingIntegrand w b n z p q := by
  dsimp only [pairingIntegrand, pairingAmplitude, pairingFieldAmplitude]
  rw [← map_sub, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map,
    inner_normalReflection_normal, inner_normalReflection_normal, inner_normalReflection_normal,
    hb _, hb _]
  ring

theorem pairingFieldAmplitude_swap (w b : ℝ → ℝ) (n p q : E) :
    pairingFieldAmplitude w b n q p = -pairingFieldAmplitude w b n p q := by
  dsimp only [pairingFieldAmplitude]
  rw [norm_sub_rev p q, ← neg_sub q p, inner_neg_left]
  ring

/-- Derivative in `z` of the vector integrand with cosine phase. -/
def pairingFieldIntegrandDeriv (w b : ℝ → ℝ) (n z : E) (a : E × E) : E →L[ℝ] E :=
  let h := a.2 - a.1
  (pairingFieldAmplitude w b n a.1 a.2 • (-Real.sin ⟪h, z⟫_ℝ • innerSL ℝ h)).smulRight h

private theorem continuous_pairingFieldIntegrandDeriv (hw : Continuous w)
    (hb : Continuous b) (n : E) :
    Continuous (Function.uncurry (pairingFieldIntegrandDeriv w b n)) := by
  apply (StrongDual.smulRightL ℝ E E).continuous₂.comp₂
  · simp only [pairingFieldAmplitude]
    fun_prop
  · fun_prop

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- Surface measure in the ambient space is invariant. Take `s = d - 1`
in dimension `d`. The proof works for every Hausdorff exponent. -/
theorem normalReflection_preserves_sphere (n : E) (s : ℝ) :
    MeasurePreserving (normalReflection n)
      (μH[s].restrict (Metric.sphere (0 : E) 1)) (μH[s].restrict (Metric.sphere (0 : E) 1)) := by
  have h : MeasurePreserving (normalReflection n) μH[s] μH[s] :=
    (normalReflection n).toIsometryEquiv.measurePreserving_hausdorffMeasure s
  have hinv : normalReflection n ⁻¹' Metric.sphere (0 : E) 1 = Metric.sphere (0 : E) 1 := by
    ext x
    simp
  simpa only [hinv] using h.restrict_preimage
    (show MeasurableSet (Metric.sphere (0 : E) 1) from Metric.isClosed_sphere.measurableSet)

/-- Change variables separately in each integral. This uses the embedding
form of the change-of-variables theorem and does not interchange the integrals. -/
theorem reflection_odd_double_integral (hμ : MeasurePreserving (normalReflection n) μ μ)
    {F : E → E → E → ℝ}
    (hF : ∀ z p q, F (normalReflection n z) (normalReflection n p) (normalReflection n q) =
      -F z p q) (z : E) :
    (∫ p, ∫ q, F (normalReflection n z) p q ∂μ ∂μ) = -(∫ p, ∫ q, F z p q ∂μ ∂μ) := by
  have he : MeasurableEmbedding (normalReflection n) :=
    (normalReflection n).toMeasurableEquiv.measurableEmbedding
  rw [← hμ.integral_comp he (fun p => ∫ q, F (normalReflection n z) p q ∂μ), ← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  rw [← hμ.integral_comp he (F (normalReflection n z) (normalReflection n p)), ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall (hF z p))

/-- Real scalar kernel defined directly by the double integral. -/
def pairingKernel (μ : Measure E) (w b : ℝ → ℝ) (n z : E) : ℝ :=
  ∫ p, ∫ q, pairingIntegrand w b n z p q ∂μ ∂μ

theorem pairingKernel_reflection_odd (hμ : MeasurePreserving (normalReflection n) μ μ)
    (w : ℝ → ℝ) (hb : Function.Even b) (z : E) :
    pairingKernel μ w b n (normalReflection n z) = -pairingKernel μ w b n z :=
  reflection_odd_double_integral hμ (pairingIntegrand_reflection w hb n) z

/-- The reflection input is discharged by an even cutoff and an invariant
measure. Differentiability and the two rapid decay estimates remain inputs. -/
theorem pairingKernel_angular_decay (hn : ‖n‖ = 1) (hθ : ‖θ‖ = 1) (ht : 0 < t)
    (hμ : MeasurePreserving (normalReflection n) μ μ) (hb : Function.Even b)
    (hdiff : Differentiable ℝ (pairingKernel μ w b n))
    (hvalue : ∀ z, |pairingKernel μ w b n z| ≤ C / (1 + ‖z‖) ^ (m + 1))
    (hderiv : ∀ z, ‖fderiv ℝ (pairingKernel μ w b n) z‖ ≤ C / (1 + ‖z‖) ^ (m + 1)) :
    |pairingKernel μ w b n (t • θ)| ≤ 2 ^ (m + 1) * C * |⟪n, θ⟫_ℝ| / (1 + t) ^ m :=
  angular_decay_of_reflection_odd hn hθ ht (pairingKernel_reflection_odd hμ w hb)
    hdiff hvalue hderiv

/-! ## Differentiation of the double integral -/

section Sphere

variable [FiniteDimensional ℝ E] [IsFiniteMeasure μ]
variable {V : Type*} [NormedAddCommGroup V]

omit [BorelSpace E] in
private theorem restrict_pair_sphere (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1) :
    (μ.prod μ).restrict (Metric.sphere (0 : E) 1 ×ˢ Metric.sphere (0 : E) 1) = μ.prod μ := by
  rw [← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hs]

private theorem integrable_pair_sphere (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1)
    {f : E × E → V} (hf : Continuous f) : Integrable f (μ.prod μ) := by
  have hc := isCompact_sphere (0 : E) 1
  rw [← restrict_pair_sphere hs]
  exact hf.continuousOn.integrableOn_compact (hc.prod hc)

variable [NormedSpace ℝ V]

private theorem double_sphere_integral_eq_zero_of_swap
    (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1)
    {F : E → E → V} (hF : Continuous (Function.uncurry F))
    (hswap : ∀ p q, F q p = -F p q) :
    (∫ p, ∫ q, F p q ∂μ ∂μ) = 0 := by
  rw [integral_integral (integrable_pair_sphere hs hF)]
  apply smul_right_injective V (show (2 : ℝ) ≠ 0 by norm_num)
  dsimp only
  rw [smul_zero, two_smul, ← neg_eq_iff_add_eq_zero, ← integral_neg]
  refine Eq.trans ?_ (integral_prod_swap (Function.uncurry F))
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => (hswap a.1 a.2).symm)

/-- The sine part of the vector field cancels by exchanging `p` and `q`.
This explains the real cosine formula without using evenness of `b`. -/
theorem pairingField_sine_eq_zero (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1)
    (hw : Continuous w) (hb : Continuous b) (n z : E) :
    (∫ p, ∫ q, (pairingFieldAmplitude w b n p q * Real.sin ⟪q - p, z⟫_ℝ) •
      (q - p) ∂μ ∂μ) = 0 := by
  apply double_sphere_integral_eq_zero_of_swap hs
  · simp only [pairingFieldAmplitude]
    fun_prop
  · intro p q
    rw [pairingFieldAmplitude_swap w b n p q, ← neg_sub q p, inner_neg_left,
      Real.sin_neg, neg_mul_neg, smul_neg]

/-- The cosine part multiplied by `-i` in the scalar kernel cancels as well. -/
theorem pairingKernel_cosine_eq_zero (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1)
    (hw : Continuous w) (hb : Continuous b) (n z : E) :
    (∫ p, ∫ q, pairingAmplitude w b n p q * Real.cos ⟪q - p, z⟫_ℝ ∂μ ∂μ) = 0 := by
  apply double_sphere_integral_eq_zero_of_swap hs
  · simp only [pairingAmplitude, pairingFieldAmplitude]
    fun_prop
  · intro p q
    unfold pairingAmplitude
    rw [pairingFieldAmplitude_swap w b n p q, ← neg_sub q p, norm_neg,
      inner_neg_left, Real.cos_neg, neg_mul, neg_mul]

/-- We use Fubini on the compact product of spheres before differentiating,
so a joint continuity check suffices for both integration variables. -/
private theorem hasFDerivAt_double_sphere (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1)
    {F : E → E × E → V} {D : E → E × E → E →L[ℝ] V}
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hd : ∀ x a, HasFDerivAt (fun y => F y a) (D x a) x) (z : E) :
    HasFDerivAt (fun x => ∫ p, ∫ q, F x (p, q) ∂μ ∂μ) (∫ a, D z a ∂μ.prod μ) z := by
  have heq (x : E) : (∫ a, F x a ∂μ.prod μ) = ∫ p, ∫ q, F x (p, q) ∂μ ∂μ :=
    integral_prod _ (integrable_pair_sphere hs
      (hF.comp (continuous_const (y := x) |>.prodMk continuous_id)))
  simp_rw [← heq]
  have hd' (x : E) (a : E × E) : fderiv ℝ (fun y => F y a) x = D x a := (hd x a).fderiv
  have hc := isCompact_sphere (0 : E) 1
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μ.prod μ)
    (F := F) (x₀ := z) Filter.univ_mem (hc.prod hc) (hc.prod hc).measurableSet
    (measure_ne_top _ _) Set.Subset.rfl hF.continuousOn
    (fun a _ x _ => (hd x a).differentiableAt.differentiableWithinAt)
    (by simp_rw [hd']; exact hD.continuousOn)
  simpa only [hd', restrict_pair_sphere hs] using h

/-- The derivative in the displacement variable is the cosine integral
with the additional linear factor `v ↦ ⟪q-p,v⟫`. -/
theorem hasFDerivAt_pairingKernel (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1)
    (hw : Continuous w) (hb : Continuous b) (n z : E) :
    HasFDerivAt (pairingKernel μ w b n)
      (∫ a : E × E, pairingAmplitude w b n a.1 a.2 •
        (Real.cos ⟪a.2 - a.1, z⟫_ℝ • innerSL ℝ (a.2 - a.1)) ∂μ.prod μ) z := by
  refine hasFDerivAt_double_sphere hs
    (F := fun x a => pairingIntegrand w b n x a.1 a.2)
    (D := fun x a => pairingAmplitude w b n a.1 a.2 •
      (Real.cos ⟪a.2 - a.1, x⟫_ℝ • innerSL ℝ (a.2 - a.1))) ?_ ?_ ?_ z
  · simp only [pairingIntegrand, pairingAmplitude, pairingFieldAmplitude]
    fun_prop
  · simp only [pairingAmplitude, pairingFieldAmplitude]
    fun_prop
  · intro x a
    exact (innerSL ℝ (a.2 - a.1)).hasFDerivAt.sin.const_mul _

/-- For the sphere kernel, continuous profiles suffice for differentiability.
The two decay estimates still require nonstationary phase. -/
theorem pairingKernel_angular_decay_on_sphere (hn : ‖n‖ = 1) (hθ : ‖θ‖ = 1) (ht : 0 < t)
    (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1)
    (hμ : MeasurePreserving (normalReflection n) μ μ)
    (hw : Continuous w) (hb : Continuous b) (heven : Function.Even b)
    (hvalue : ∀ z, |pairingKernel μ w b n z| ≤ C / (1 + ‖z‖) ^ (m + 1))
    (hderiv : ∀ z, ‖fderiv ℝ (pairingKernel μ w b n) z‖ ≤ C / (1 + ‖z‖) ^ (m + 1)) :
    |pairingKernel μ w b n (t • θ)| ≤ 2 ^ (m + 1) * C * |⟪n, θ⟫_ℝ| / (1 + t) ^ m :=
  pairingKernel_angular_decay hn hθ ht hμ heven
    (fun z => (hasFDerivAt_pairingKernel hs hw hb n z).differentiableAt) hvalue hderiv

/-! ## Identification with the negative divergence in §4 -/

/-- The vector field `T` written using the real part of the plane wave. -/
def pairingField (μ : Measure E) (w b : ℝ → ℝ) (n z : E) : E :=
  ∫ p, ∫ q, (pairingFieldAmplitude w b n p q * Real.cos ⟪q - p, z⟫_ℝ) • (q - p) ∂μ ∂μ

theorem hasFDerivAt_pairingField (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1)
    (hw : Continuous w) (hb : Continuous b) (n z : E) :
    HasFDerivAt (pairingField μ w b n) (∫ a, pairingFieldIntegrandDeriv w b n z a ∂μ.prod μ) z := by
  refine hasFDerivAt_double_sphere hs
    (F := fun x a => (pairingFieldAmplitude w b n a.1 a.2 *
      Real.cos ⟪a.2 - a.1, x⟫_ℝ) • (a.2 - a.1))
    ?_ (continuous_pairingFieldIntegrandDeriv hw hb n) ?_ z
  · simp only [pairingFieldAmplitude]
    fun_prop
  · intro x a
    exact ((innerSL ℝ (a.2 - a.1)).hasFDerivAt.cos.const_mul _).smul_const _

/-- In finite dimension the negative divergence is minus the trace of
the Fréchet derivative. This calculation only needs continuity of the
profiles and finiteness of the measure supported on the sphere. -/
theorem pairingKernel_eq_neg_trace_fderiv (hs : ∀ᵐ p ∂μ, p ∈ Metric.sphere (0 : E) 1)
    (hw : Continuous w) (hb : Continuous b) (n z : E) :
    pairingKernel μ w b n z =
      -LinearMap.trace ℝ E (fderiv ℝ (pairingField μ w b n) z).toLinearMap := by
  let tr : (E →L[ℝ] E) →L[ℝ] ℝ :=
    ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have htr (c : E →L[ℝ] ℝ) (v : E) : tr (c.smulRight v) = c v := by
    change LinearMap.trace ℝ E (c.toLinearMap.smulRight v) = _
    rw [LinearMap.trace_smulRight]
    rfl
  have hD : Continuous (pairingFieldIntegrandDeriv w b n z) :=
    (continuous_pairingFieldIntegrandDeriv hw hb n).comp
      (continuous_const (y := z) |>.prodMk continuous_id)
  have hF : Continuous (fun a : E × E => pairingIntegrand w b n z a.1 a.2) := by
    simp only [pairingIntegrand, pairingAmplitude, pairingFieldAmplitude]
    fun_prop
  rw [(hasFDerivAt_pairingField hs hw hb n z).fderiv]
  change (∫ p, ∫ q, pairingIntegrand w b n z p q ∂μ ∂μ) =
    -tr (∫ a, pairingFieldIntegrandDeriv w b n z a ∂μ.prod μ)
  rw [← tr.integral_comp_comm (integrable_pair_sphere hs hD), ← integral_neg,
    ← integral_prod _ (integrable_pair_sphere hs hF)]
  apply integral_congr_ae
  filter_upwards with a
  simp only [pairingIntegrand, pairingAmplitude, pairingFieldIntegrandDeriv, htr]
  change _ = -(pairingFieldAmplitude w b n a.1 a.2 *
    (-Real.sin ⟪a.2 - a.1, z⟫_ℝ * ⟪a.2 - a.1, a.2 - a.1⟫_ℝ))
  rw [real_inner_self_eq_norm_sq]
  ring

end Sphere

/-! ## Specialization to the surface measure from polar coordinates -/

section Polar

open scoped Pointwise

/-- Surface measure from the Euclidean polar integration formula, pushed
forward along the inclusion of the sphere into the ambient space. -/
abbrev pairingSphereMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : Measure E :=
  (volume : Measure E).toSphere.map (Subtype.val : Metric.sphere (0 : E) 1 → E)

variable [FiniteDimensional ℝ E]

theorem ae_mem_pairingSphereMeasure :
    ∀ᵐ p ∂pairingSphereMeasure E, p ∈ Metric.sphere (0 : E) 1 := by
  apply (MeasurableEmbedding.subtypeVal Metric.isClosed_sphere.measurableSet).ae_map_iff.mpr
  exact Filter.Eventually.of_forall fun p => p.property

/-- Polar surface measure of a set is dimension times the volume of its
truncated cone. Reflection preserves volume and commutes with radial scaling. -/
theorem normalReflection_preserves_pairingSphereMeasure (n : E) :
    MeasurePreserving (normalReflection n) (pairingSphereMeasure E) (pairingSphereMeasure E) := by
  let R := normalReflection n
  have hpolar (s : Set E) (hs : MeasurableSet s) :
      pairingSphereMeasure E s = Module.finrank ℝ E *
        volume (Set.Ioo (0 : ℝ) 1 • (Metric.sphere (0 : E) 1 ∩ s)) := by
    rw [pairingSphereMeasure, Measure.map_apply measurable_subtypeVal hs,
      Measure.toSphere_apply' _ (measurable_subtypeVal hs),
      Set.image_preimage_eq_range_inter, Subtype.range_coe]
  refine ⟨R.continuous.measurable, ?_⟩
  ext s hs
  have hcone : Set.Ioo (0 : ℝ) 1 • (Metric.sphere (0 : E) 1 ∩ R ⁻¹' s) =
      R ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Metric.sphere (0 : E) 1 ∩ s)) := by
    ext x
    rw [Set.mem_preimage]
    constructor
    · rintro ⟨a, ha, y, ⟨hy, hys⟩, rfl⟩
      exact ⟨a, ha, R y, ⟨by simpa using hy, hys⟩, (map_smul R a y).symm⟩
    · rintro ⟨a, ha, y, ⟨hy, hys⟩, heq⟩
      refine ⟨a, ha, R.symm y, ⟨by simpa using hy, ?_⟩, ?_⟩
      · simpa using hys
      · change a • y = R x at heq
        change a • R.symm y = x
        rw [← map_smul, heq, R.symm_apply_apply]
  rw [Measure.map_apply R.continuous.measurable hs, hpolar _ (R.continuous.measurable hs),
    hpolar s hs, hcone, R.measurePreserving.measure_preimage_emb
      R.toMeasurableEquiv.measurableEmbedding]

/-- With polar surface measure the only analytic bounds required are rapid
decay of the kernel and its first derivative. -/
theorem pairingKernel_angular_decay_polar (hn : ‖n‖ = 1) (hθ : ‖θ‖ = 1) (ht : 0 < t)
    (hw : Continuous w) (hb : Continuous b) (heven : Function.Even b)
    (hvalue : ∀ z, |pairingKernel (pairingSphereMeasure E) w b n z| ≤
      C / (1 + ‖z‖) ^ (m + 1))
    (hderiv : ∀ z, ‖fderiv ℝ (pairingKernel (pairingSphereMeasure E) w b n) z‖ ≤
      C / (1 + ‖z‖) ^ (m + 1)) :
    |pairingKernel (pairingSphereMeasure E) w b n (t • θ)| ≤
      2 ^ (m + 1) * C * |⟪n, θ⟫_ℝ| / (1 + t) ^ m :=
  pairingKernel_angular_decay_on_sphere hn hθ ht ae_mem_pairingSphereMeasure
    (normalReflection_preserves_pairingSphereMeasure n) hw hb heven hvalue hderiv

end Polar

end

end Gap
