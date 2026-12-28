-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.GraphBase

/-!
# Weak derivatives of graph elements

Each compactly supported real test gives a complex-linear equation on value-gradient
pairs. Its kernel is closed in the product L² norm. Integration by parts puts the
smooth jets in every such kernel, so the equations hold throughout the graph space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Gap
namespace Graph

variable {d : ℕ} {U : Set (Space d)}

/-- Pair against a real L² test in the first slot, leaving the second slot complex-linear. -/
private def testPair {ψ : Space d → ℝ} (hψ : MemLp ψ 2 (volume.restrict U)) :
    Mode U →L[ℂ] ℂ :=
  innerSL ℂ ((hψ.ofReal (K := ℂ)).toLp _)

private theorem testPair_apply {ψ : Space d → ℝ} (hψ : MemLp ψ 2 (volume.restrict U))
    (u : Mode U) :
    testPair hψ u = ∫ x in U, ψ x • u x := by
  rw [testPair, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hψ.ofReal (K := ℂ)).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply', RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul]

private theorem testPair_re {ψ : Space d → ℝ} (hψ : MemLp ψ 2 (volume.restrict U))
    (u : Mode U) :
    (testPair hψ u).re = ∫ x in U, (u x).re * ψ x := by
  rw [testPair_apply]
  have hi : Integrable (fun x => ψ x • u x) (volume.restrict U) :=
    memLp_one_iff_integrable.mp (hψ.smul (Lp.memLp u))
  refine (integral_re hi).symm.trans (integral_congr_ae ?_)
  filter_upwards with x
  rw [RCLike.smul_re, mul_comm]
  rfl

/-- The distributional equation for one coordinate and one test is the vanishing
of this functional, with `ψ` the directional derivative of `φ`. -/
private def weakEquation (i : Fin d) {φ ψ : Space d → ℝ}
    (hφ : MemLp φ 2 (volume.restrict U)) (hψ : MemLp ψ 2 (volume.restrict U)) :
    Ambient U →L[ℂ] ℂ where
  toFun z := testPair hψ (val z) + testPair hφ (grad z i)
  map_add' a b := by
    change testPair hψ (val a + val b) + testPair hφ (grad a i + grad b i) = _
    rw [map_add, map_add, add_add_add_comm]
  map_smul' c a := by
    change testPair hψ (c • val a) + testPair hφ (c • grad a i) = _
    simp only [map_smul, RingHom.id_apply, smul_add]
  cont := by unfold val grad; fun_prop

/-- A test supported inside U turns the pairing with an L² representative into
an unrestricted integral against any function representing it on U. -/
private theorem testPair_eq_integral (hU : MeasurableSet U)
    {ψ : Space d → ℝ} (hψ : MemLp ψ 2 (volume.restrict U)) (hs : tsupport ψ ⊆ U)
    {u : Mode U} {f : Space d → ℂ} (hu : ∀ᵐ x ∂volume.restrict U, u x = f x) :
    testPair hψ u = ∫ x, ψ x • f x := by
  rw [testPair_apply]
  calc
    _ = ∫ x in U, ψ x • f x := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    _ = _ := by
      rw [← integral_indicator hU]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),
          zero_smul]

/-- The test and its derivative have compact support, so all three products
needed for integration by parts are integrable on the entire Euclidean space. -/
private theorem smooth_ibp {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {f : Space d → ℂ} (hf : ContDiff ℝ 2 f) (v : Space d) :
    (∫ x, φ x • fderiv ℝ f x v) = -(∫ x, fderiv ℝ φ x v • f x) := by
  have hDφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDf : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact (hDφ.smul hf.continuous).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ v).smul_right (f' := f))
  · exact (hφ.continuous.smul hDf).integrable_of_hasCompactSupport
      (hc.smul_right (f' := fun x => fderiv ℝ f x v))
  · exact (hφ.continuous.smul hf.continuous).integrable_of_hasCompactSupport
      (hc.smul_right (f' := f))
  · exact fun x _ => hφ.differentiable (by simp) x
  · exact fun x _ => hf.differentiable (by decide) x

/-- A smooth jet belongs to the kernel for each individual test.
Taking the closed complex span preserves membership in this kernel. -/
private theorem space_le_weak_ker (hU : MeasurableSet U) (i : Fin d)
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (h₀ : MemLp φ 2 (volume.restrict U))
    (h₁ : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
      (volume.restrict U)) :
    space U ≤ (weakEquation i h₀ h₁).ker := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (weakEquation i h₀ h₁).isClosed_ker
  rintro z ⟨f, hf, hz⟩
  change testPair h₁ (val z) + testPair h₀ (grad z i) = 0
  rw [testPair_eq_integral hU h₁ ((tsupport_fderiv_apply_subset ℝ _).trans hs) hz.value,
    testPair_eq_integral hU h₀ hs (hz.deriv i), smooth_ibp hφ hc hf, add_neg_cancel]

/-- The real part of a graph element has the real parts of its gradient
coordinates as weak derivatives. We use only measurability of U from the
domain hypothesis. No boundary condition is imposed. -/
theorem admissible_re (hU : Domain U) (z : H U) :
    Admissible U (fun p => (J U z p).re) (fun i p => (grad z.val i p).re) := by
  refine ⟨(Lp.memLp (J U z)).re, fun i => ⟨(Lp.memLp (grad z.val i)).re, ?_⟩⟩
  intro φ hφ hc hs
  have h₀ : MemLp φ 2 (volume.restrict U) :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have h₁ : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2
      (volume.restrict U) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  have heq := space_le_weak_ker hU.isOpen.measurableSet i hφ hc hs h₀ h₁ z.property
  change testPair h₁ (J U z) + testPair h₀ (grad z.val i) = 0 at heq
  rw [← testPair_re h₁, ← testPair_re h₀, eq_neg_of_add_eq_zero_left heq, Complex.neg_re]

end Graph
end Gap
