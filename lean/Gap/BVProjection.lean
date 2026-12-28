-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Reduced
public import TauCeti.Analysis.BoundedVariation.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.Slicing.ReducedBoundary
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.MeasureTheory.Function.AreaFormula.Multiplicity
public import TauCeti.MeasureTheory.Function.Coarea.LineSection
public import TauCeti.MeasureTheory.Function.LocallyIntegrable

@[expose] public noncomputable section
open MeasureTheory Set Module TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace Gap

private theorem frontier_ae_reducedBoundary {d : ℕ} (hd : 2 ≤ d) {U : Set (Space d)}
    (hU : Domain U) (hc : Convex ℝ U) (hp : TauCeti.perimeter volume ⊤ U < ⊤) :
    frontier U =ᵐ[μHE[(d - 1 : ℕ)]] TauCeti.reducedBoundary volume ⊤ U := by
  have hn : 2 ≤ finrank ℝ (Space d) := by rwa [finrank_euclideanSpace_fin]
  have hu : LocallyIntegrableOn (U.indicator (1 : Space d → ℝ))
      (⊤ : Opens (Space d)) volume :=
    locallyIntegrableOn_indicator_const hU.isOpen.measurableSet.nullMeasurableSet 1
  rw [TauCeti.perimeter_def] at hp
  have h := TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary hn hu
    (fun _ _ hK => ⟨⊤, hK, hp.ne⟩)
  have hi : (interior U).Nonempty := by simpa only [hU.isOpen.interior_eq] using hU.nonempty
  simpa only [hc.essentialBoundary_eq_frontier hi, Opens.coe_top, inter_univ,
    finrank_euclideanSpace_fin] using h

private theorem tsum_indicator_fiber {X : Type*} (S F T : Set X) :
    (∑' x : ↥(F ∩ T), S.indicator (1 : X → ℝ≥0∞) x) =
      ((S ∩ F) ∩ T).encard.toENNReal := by
  rw [tsum_subtype, indicator_indicator, ← tsum_subtype, Pi.one_def, ENNReal.tsum_set_one,
    inter_comm (F ∩ T), inter_assoc]

/-
The projection and volume calculations below are adapted from
TauCeti.Analysis.BoundedVariation.Slicing.ReducedBoundary to transport weighted
fiber sums from the reduced boundary to the full frontier.

Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file ../third_party/LICENSE-TauCeti.
Authors: The Tau Ceti contributors
-/
/-- The transverse area formula on the convex frontier. The weighted slicing formula
uses the absolute normal component as the tangential Jacobian. The exceptional part
of the frontier changes the fiber sums only on a null set in the hyperplane. -/
private theorem lintegral_projection_frontier {d : ℕ} (hd : 2 ≤ d) {U : Set (Space d)}
    (hU : Domain U) (hc : Convex ℝ U) (hp : TauCeti.perimeter volume ⊤ U < ⊤)
    {N : Space d → Space d} (he : ∀ x ∈ TauCeti.reducedBoundary volume ⊤ U,
      N x = TauCeti.outerNormal volume ⊤ U x)
    {θ : Space d} (hθ : ‖θ‖ = 1) {S : Set (Space d)} (hS : MeasurableSet S) :
    (∫⁻ x in S, ENNReal.ofReal |⟪N x, θ⟫|
      ∂(μHE[(d - 1 : ℕ)]).restrict (TauCeti.reducedBoundary volume ⊤ U)) =
    ∫⁻ y : (ℝ ∙ θ)ᗮ, ((S ∩ frontier U) ∩
      (ℝ ∙ θ)ᗮ.orthogonalProjectionOnto ⁻¹' {y}).encard.toENNReal := by
  have hn : 2 ≤ finrank ℝ (Space d) := by rwa [finrank_euclideanSpace_fin]
  have hne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
  let w := S.indicator (1 : Space d → ℝ≥0∞)
  have hw : Measurable w := measurable_const.indicator hS
  have hslice := TauCeti.setLIntegral_abs_inner_outerNormal_mul_eq_lintegral_tsum
    hn hp.ne hθ hw.aemeasurable
  rw [finrank_euclideanSpace_fin] at hslice
  have hP : LocallyLipschitzOn (frontier U) (ℝ ∙ θ)ᗮ.orthogonalProjectionOnto :=
    (ℝ ∙ θ)ᗮ.orthogonalProjectionOnto.lipschitzWith.locallyLipschitz.locallyLipschitzOn
  have hsums := hP.tsum_fiber_congr_ae_set TauCeti.reducedBoundary_subset_frontier
    Subset.rfl (frontier_ae_reducedBoundary hd hU hc hp).symm w
  have hk : finrank ℝ (ℝ ∙ θ)ᗮ = d - 1 := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one hne,
      finrank_euclideanSpace_fin]
  rw [← hk, InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at hsums
  refine Eq.trans ?_ (hslice.trans ?_)
  · rw [← lintegral_indicator hS]
    refine setLIntegral_congr_fun TauCeti.measurableSet_reducedBoundary ?_
    intro x hx
    by_cases hxS : x ∈ S <;> simp [w, hxS, he x hx]
  · refine lintegral_congr_ae ?_
    filter_upwards [hsums] with y hy
    exact (TauCeti.tsum_inter_preimage_orthogonalProjectionOnto_singleton hne _ w y).symm.trans
      (hy.trans (tsum_indicator_fiber S (frontier U) _))

/-- The reduced-boundary measure of an open convex domain satisfies the polar
area formula in every unit direction, for any measurable extension of its normal. -/
theorem bv_projection {d : ℕ} (hd : 2 ≤ d) {U : Set (Space d)} (hU : Domain U)
    (hc : Convex ℝ U) (hp : TauCeti.perimeter volume ⊤ U < ⊤)
    {N : Space d → Space d} (hN : Measurable N)
    (he : ∀ x ∈ TauCeti.reducedBoundary volume ⊤ U, N x = TauCeti.outerNormal volume ⊤ U x) :
    ∀ θ, ‖θ‖ = 1 → PolarAreaFormula U
      ((μHE[(d - 1 : ℕ)]).restrict (TauCeti.reducedBoundary volume ⊤ U)) N θ := by
  intro θ hθ
  -- Adapted from Gap.exists_polarError_projection, retaining the coordinate isometry.
  have : Fact (finrank ℝ (Space d) = d - 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  have hne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ]; norm_num)
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d - 1) hne
  let P := (ℝ ∙ θ)ᗮ.orthogonalProjectionOnto
  let π := b.repr.toLinearEquiv.toLinearMap.comp P.toLinearMap
  refine PolarAreaFormula.of_projection hd hθ hN π ?_ ?_
  · intro x
    change ‖b.repr (P x)‖ ^ 2 + _ = _
    rw [b.repr.norm_map, Submodule.norm_sq_eq_add_norm_sq_projection x (ℝ ∙ θ), add_comm]
    change _ = ‖(ℝ ∙ θ).starProjection x‖ ^ 2 + ‖P x‖ ^ 2
    rw [Submodule.starProjection_unit_singleton ℝ hθ, norm_smul, hθ, mul_one,
      Real.norm_eq_abs, sq_abs]
  · intro S hS
    rw [lintegral_projection_frontier hd hU hc hp he hθ hS,
      ← b.repr.measurePreserving.lintegral_comp_emb b.repr.toHomeomorph.measurableEmbedding]
    apply lintegral_congr
    intro y
    have hf : π ⁻¹' {b.repr y} = P ⁻¹' {y} := by
      ext x
      exact b.repr.injective.eq_iff
    rw [hf]

end Gap
