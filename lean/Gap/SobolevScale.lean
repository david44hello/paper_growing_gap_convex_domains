-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Pointwise

namespace Gap

variable {d : ℕ} {U : Set (Space d)} {k : ℝ}

/-- Haar change of variables on the image defining `dilate`. Both quadratic
forms will acquire this same positive factor. -/
private theorem integral_pullback (hk : 0 < k) (U : Set (Space d)) (F : Space d → ℝ) :
    (∫ x in U, F (k • x)) = (k ^ d)⁻¹ * ∫ y in dilate k U, F y := by
  simpa only [finrank_euclideanSpace_fin, smul_eq_mul, Space] using!
    Measure.setIntegral_comp_smul_of_pos volume F U hk

/-- The pullback preserves square integrability, including a.e. measurability.
Openness lets us restrict the pushforward to the measurable image. -/
private theorem memLp_pullback (hU : IsOpen U) (hk : 0 < k) {f : Space d → ℝ}
    (hf : MemLp f 2 (volume.restrict (dilate k U))) :
    MemLp (fun x => f (k • x)) 2 (volume.restrict U) := by
  have hmeas : MeasurableSet (dilate k U) := (hU.smul₀ hk.ne').measurableSet
  have hmap := Measure.restrict_map (μ := (volume : Measure (Space d)))
    (measurable_const_smul k) hmeas
  unfold dilate at hmap
  rw [preimage_image_eq U (smul_right_injective _ hk.ne')] at hmap
  refine MemLp.comp_of_map (f := fun x : Space d => k • x) ?_
    (measurable_const_smul k).aemeasurable
  rw [← hmap, Measure.map_addHaar_smul volume hk.ne', Measure.restrict_smul]
  exact hf.smul_measure ENNReal.ofReal_ne_top

/-- Pull back the function by `x ↦ k • x` and each weak derivative by the
same map with an extra factor `k`. The only functions differentiated here
are the smooth test functions. -/
private theorem admissible_pullback (hU : IsOpen U) (hk : 0 < k)
    {f : Space d → ℝ} {g : Fin d → Space d → ℝ}
    (hf : Admissible (dilate k U) f g) :
    Admissible U (fun x => f (k • x)) (fun i x => k * g i (k • x)) := by
  refine ⟨memLp_pullback hU hk hf.1, fun i => ?_⟩
  obtain ⟨hgi, hweak⟩ := hf.2 i
  refine ⟨(memLp_pullback hU hk hgi).const_mul k, ?_⟩
  intro φ hφ hc hs
  -- A test on U pushes forward to a test on kU by inverse dilation.
  let ψ : Space d → ℝ := fun y => φ (k⁻¹ • y)
  have hψ : ContDiff ℝ ∞ ψ := by
    unfold ψ
    fun_prop
  have hsψ : tsupport ψ ⊆ dilate k U := by
    intro y hy
    have hy' : k⁻¹ • y ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (f := fun z => k⁻¹ • z)
        (continuous_const_smul _) hy
    exact ⟨k⁻¹ • y, hs hy', smul_inv_smul₀ hk.ne' y⟩
  have htest := hweak ψ hψ (hc.comp_smul (inv_ne_zero hk.ne')) hsψ
  have hd (x v : Space d) : k * fderiv ℝ ψ (k • x) v = fderiv ℝ φ x v := by
    dsimp only [ψ]
    rw [fderiv_comp_smul, inv_smul_smul₀ hk.ne']
    exact mul_inv_cancel_left₀ hk.ne' (fderiv ℝ φ x v)
  let v := EuclideanSpace.single i (1 : ℝ)
  calc
    (∫ x in U, f (k • x) * fderiv ℝ φ x v) =
        k * (∫ x in U, f (k • x) * fderiv ℝ ψ (k • x) v) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [mul_left_comm k, hd]
    _ = -(k * (∫ x in U, g i (k • x) * ψ (k • x))) := by
      rw [integral_pullback hk U (fun y => f y * fderiv ℝ ψ y v),
        integral_pullback hk U (fun y => g i y * ψ y), htest, mul_neg, mul_neg]
    _ = -(∫ x in U, k * g i (k • x) * φ x) := by
      simp only [ψ, inv_smul_smul₀ hk.ne', mul_assoc, integral_const_mul]

/-- For each nonzero coefficient vector the mass on `U` is the positive
mass on `dilate k U` times `(k ^ d)⁻¹`. The energy has the additional
factor `k ^ 2` from the weak derivatives. -/
private theorem trial_pullback (hU : IsOpen U) (hk : 0 < k)
    {m : ℕ} {e : ℝ} (htrial : Trial (dilate k U) m e) :
    Trial U m (k ^ 2 * e) := by
  obtain ⟨u, g, hu, hbound⟩ := htrial
  refine ⟨fun j x => u j (k • x), fun j i x => k * g j i (k • x),
    fun j => admissible_pullback hU hk (hu j), ?_⟩
  intro a ha
  let M : Space d → ℝ := fun y => (∑ j, a j * u j y) ^ 2
  let E : Space d → ℝ := fun y => ∑ i, (∑ j, a j * g j i y) ^ 2
  have h : 0 < (∫ y in dilate k U, M y) ∧
      (∫ y in dilate k U, E y) ≤ e * (∫ y in dilate k U, M y) := hbound a ha
  have hJ : 0 < (k ^ d)⁻¹ := by positivity
  have hsum (x : Space d) (i : Fin d) :
      (∑ j, a j * (k * g j i (k • x))) = k * ∑ j, a j * g j i (k • x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have henergy :
      (∫ x in U, ∑ i, (∑ j, a j * (k * g j i (k • x))) ^ 2) =
        k ^ 2 * ((k ^ d)⁻¹ * ∫ y in dilate k U, E y) := by
    rw [← integral_pullback hk U E, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [E]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hsum, mul_pow]
  dsimp only
  rw [integral_pullback hk U (fun y => (∑ j, a j * u j y) ^ 2), henergy]
  refine ⟨mul_pos hJ h.1, ?_⟩
  calc
    _ ≤ k ^ 2 * ((k ^ d)⁻¹ * (e * ∫ y in dilate k U, M y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.2 hJ.le) (sq_nonneg k)
    _ = k ^ 2 * e * ((k ^ d)⁻¹ * ∫ y in dilate k U, M y) := by ring

/-- Neumann rank bound under dilation to unit frequency. A trial with bound
`e < 1` pulls back with bound `k² e < k²`, preserving the open endpoint. -/
theorem upper_dilate {d : ℕ} {U : Set (Space d)} {k : ℝ} {n : ℕ}
    (hU : Domain U) (hk : 0 < k) (hN : Upper U (k ^ 2) n) :
    Upper (dilate k U) 1 n := by
  intro m e he he1 ht
  exact hN m (k ^ 2 * e) (mul_nonneg (sq_nonneg k) he)
    (mul_lt_of_lt_one_right (pow_pos hk 2) he1) (trial_pullback hU.isOpen hk ht)

end Gap
