-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions

@[expose] public section

open MeasureTheory
open scoped ContDiff Pointwise
open HeatDomain (mass energy testFunctions dirichletUpperBounds eigenvalue)

namespace Gap

variable {d : ℕ} {U W : Set (Space d)} {k m : ℝ} {u : Space d → ℝ}

-- Precomposition acts on the ambient vector space before restriction to any test space.
private noncomputable abbrev pull (k : ℝ) : (Space d → ℝ) →ₗ[ℝ] (Space d → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun x => k • x)

-- A nonzero scale preserves compact support. The preimage inclusion locates it in U.
private theorem pull_test (hk : k ≠ 0) (hWU : (fun x => k • x) ⁻¹' W ⊆ U)
    (hu : u ∈ testFunctions W) : pull k u ∈ testFunctions U := by
  have hs : ContDiff ℝ ∞ (fun x : Space d => k • x) := contDiff_const_smul k
  refine ⟨hu.1.comp hs, hu.2.1.comp_smul hk, ?_⟩
  exact (tsupport_comp_subset_preimage u hs.continuous).trans
    ((Set.preimage_mono hu.2.2).trans hWU)

-- Both quadratic forms have the same Haar change-of-variables factor.
private theorem integral_pull (hk : 0 < k) (f : Space d → ℝ) :
    (∫ x, f (k • x)) = (k ^ d)⁻¹ * ∫ x, f x := by
  simpa only [Space, finrank_euclideanSpace_fin, smul_eq_mul] using
    Measure.integral_comp_smul_of_nonneg volume f k (hR := hk.le)

private theorem mass_pull (hk : 0 < k) (u : Space d → ℝ) :
    mass (pull k u) = (k ^ d)⁻¹ * mass u :=
  integral_pull hk (fun x => u x ^ 2)

-- Each directional derivative acquires one further factor of k by the chain rule.
private theorem deriv_pull (hu : ContDiff ℝ ∞ u) (k : ℝ) (x v : Space d) :
    fderiv ℝ (pull k u) x v = k * fderiv ℝ u (k • x) v := by
  have hs : HasFDerivAt (fun y : Space d => k • y) (k • ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul k
  have hd := (hu.differentiable (by simp) (k • x)).hasFDerivAt
  change fderiv ℝ (u ∘ fun y => k • y) x v = _
  rw [(hd.comp x hs).fderiv]
  exact map_smul (fderiv ℝ u (k • x)) k v

private theorem energy_pull (hk : 0 < k) (hu : ContDiff ℝ ∞ u) :
    energy (pull k u) = k ^ 2 * ((k ^ d)⁻¹ * energy u) := by
  let g := fun x => ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1)) ^ 2
  calc
    energy (pull k u) = ∫ x, k ^ 2 * g (k • x) := by
      unfold energy
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [g, deriv_pull hu, mul_pow, Finset.mul_sum]
    _ = _ := by rw [integral_const_mul, integral_pull hk g]; rfl

-- The pullback is injective because scalar multiplication on the domain is surjective.
-- Its image of a trial space has the same dimension. No division by mass is needed.
private theorem pull_bound {j : ℕ} (hk : 0 < k) (hWU : (fun x => k • x) ⁻¹' W ⊆ U)
    (hm : m ∈ dirichletUpperBounds W j) : k ^ 2 * m ∈ dirichletUpperBounds U j := by
  obtain ⟨V, hV, hdim, he⟩ := hm
  have hinj : Function.Injective (pull (d := d) k) :=
    LinearMap.funLeft_injective_of_surjective ℝ ℝ (fun x : Space d => k • x)
      (fun x => ⟨k⁻¹ • x, smul_inv_smul₀ hk.ne' x⟩)
  refine ⟨V.map (pull k), ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact pull_test hk.ne' hWU (hV hu)
  · exact (V.equivMapOfInjective _ hinj).finrank_eq.symm.trans hdim
  · rintro _ ⟨u, hu, rfl⟩
    rw [energy_pull hk (hV hu).1, mass_pull hk]
    calc
      _ ≤ k ^ 2 * ((k ^ d)⁻¹ * (m * mass u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (he u hu) (by positivity)) (sq_nonneg k)
      _ = _ := by ring

-- Apply the same argument to k and its inverse to identify the entire sets of bounds.
private theorem bounds_dilate (hk : 0 < k) (U : Set (Space d)) (j : ℕ) :
    dirichletUpperBounds U j = k ^ 2 • dirichletUpperBounds (dilate k U) j := by
  ext m
  constructor
  · intro hm
    refine ⟨k⁻¹ ^ 2 * m, pull_bound (inv_pos.mpr hk) ?_ hm, ?_⟩
    · exact fun x hx => (Set.mem_smul_set_iff_inv_smul_mem₀ hk.ne' U x).mpr hx
    · change k ^ 2 * (k⁻¹ ^ 2 * m) = m
      rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 2 hk.ne')]
  · rintro ⟨b, hb, rfl⟩
    refine pull_bound hk ?_ hb
    exact fun x hx => (Set.smul_mem_smul_set_iff₀ hk.ne' U x).mp hx

/-- Dilation divides each variational eigenvalue by the square of the scale.
The real infimum formula also covers empty sets of trial bounds. -/
theorem eigenvalue_dilate (hk : 0 < k) (U : Set (Space d)) (j : ℕ) :
    eigenvalue (dilate k U) j = eigenvalue U j / k ^ 2 := by
  unfold eigenvalue
  rw [bounds_dilate hk U, Real.sInf_smul_of_nonneg (sq_nonneg k), smul_eq_mul,
    eq_div_iff (pow_ne_zero 2 hk.ne'), mul_comm]

/-- The unit-energy count on the dilate retains every index at the closed endpoint.
Only nonemptiness from `hU` is needed to unfold the two counts. -/
theorem closed_dilate (hU : Domain U) (hk : 0 < k) :
    closedCount (dilate k U) 1 = closedCount U (k ^ 2) := by
  have hW : (dilate k U).Nonempty := hU.nonempty.image _
  unfold closedCount HeatDomain.count
  rw [ite_eq_right hW.ne_empty, ite_eq_right hU.nonempty.ne_empty]
  apply congrArg Set.ncard
  ext j
  change eigenvalue (dilate k U) j ≤ 1 ↔ eigenvalue U j ≤ k ^ 2
  rw [eigenvalue_dilate hk, div_le_iff₀ (pow_pos hk 2), one_mul]

end Gap
