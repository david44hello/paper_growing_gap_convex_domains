-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Orbit

/-!
# Product frames for the two-sphere phase

In the boundary-volume pairing the phase is the inner product of `q - p` with
a fixed direction. The frames supply the individual smooth motions and
their invariance. We derive product invariance and the squared derivative
identity for s-finite measures. The integral formulas use finite measures
carried by compact sets.
-/

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Gap
namespace Orbit

section Product

variable {X Y ι κ : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Each index moves just one component. The stationary component has zero velocity. -/
def Frame.prod (F : Frame μ ι) (G : Frame ν κ) :
    Frame (μ.prod ν) (Sum ι κ) where
  act := Sum.elim (fun i t => Prod.map (F.act i t) id) (fun j t => Prod.map id (G.act j t))
  vf := Sum.elim (fun i z => (F.vf i z.1, 0)) (fun j z => (0, G.vf j z.2))
  at_zero := by
    rintro (i | j) ⟨x, y⟩
    · exact Prod.ext (F.at_zero i x) rfl
    · exact Prod.ext rfl (G.at_zero j y)
  smooth := by
    rintro (i | j)
    · exact ((F.smooth i).comp₂ contDiff_fst contDiff_snd.fst).prodMk contDiff_snd.snd
    · exact contDiff_snd.fst.prodMk ((G.smooth j).comp₂ contDiff_fst contDiff_snd.snd)
  vf_smooth := by
    rintro (i | j)
    · exact ((F.vf_smooth i).comp contDiff_fst).prodMk contDiff_const
    · exact contDiff_const.prodMk ((G.vf_smooth j).comp contDiff_snd)
  deriv := by
    rintro (i | j) ⟨x, y⟩
    · exact (F.deriv i x).prodMk (hasDerivAt_const (0 : ℝ) y)
    · exact (hasDerivAt_const (0 : ℝ) x).prodMk (G.deriv j y)
  preserve := by
    rintro (i | j) t
    · exact (F.preserve i t).prod (MeasurePreserving.id ν)
    · exact (MeasurePreserving.id μ).prod (G.preserve j t)

variable (F : Frame μ ι) (G : Frame ν κ)

@[simp] theorem Frame.prod_act_inl (i : ι) (t : ℝ) (z : X × Y) :
    (F.prod G).act (.inl i) t z = (F.act i t z.1, z.2) := rfl

@[simp] theorem Frame.prod_act_inr (j : κ) (t : ℝ) (z : X × Y) :
    (F.prod G).act (.inr j) t z = (z.1, G.act j t z.2) := rfl

@[simp] theorem Frame.prod_vf_inl (i : ι) (z : X × Y) :
    (F.prod G).vf (.inl i) z = (F.vf i z.1, 0) := rfl

@[simp] theorem Frame.prod_vf_inr (j : κ) (z : X × Y) :
    (F.prod G).vf (.inr j) z = (0, G.vf j z.2) := rfl

/-- On the first factor the difference of linear phases contributes a minus sign. -/
theorem diff_prod_sub_inl (A : X →L[ℝ] ℝ) (B : Y →L[ℝ] ℝ) (i : ι) (p : X) (q : Y) :
    diff (F.prod G) (.inl i) (fun z => B z.2 - A z.1) (p, q) = -diff F i A p := by
  change diff (F.prod G) (.inl i)
    (B.comp (.snd ℝ X Y) - A.comp (.fst ℝ X Y) : X × Y →L[ℝ] ℝ) (p, q) = _
  simp only [diff, ContinuousLinearMap.fderiv]
  simp

/-- On the second factor the sign is positive. -/
theorem diff_prod_sub_inr (A : X →L[ℝ] ℝ) (B : Y →L[ℝ] ℝ) (j : κ) (p : X) (q : Y) :
    diff (F.prod G) (.inr j) (fun z => B z.2 - A z.1) (p, q) = diff G j B q := by
  change diff (F.prod G) (.inr j)
    (B.comp (.snd ℝ X Y) - A.comp (.fst ℝ X Y) : X × Y →L[ℝ] ℝ) (p, q) = _
  simp only [diff, ContinuousLinearMap.fderiv]
  simp

/-- The two families are indexed by a disjoint sum, so squaring produces no mixed terms. -/
theorem sum_sq_diff_prod_sub [Fintype ι] [Fintype κ]
    (A : X →L[ℝ] ℝ) (B : Y →L[ℝ] ℝ) (p : X) (q : Y) :
    (∑ i, (diff (F.prod G) i (fun z => B z.2 - A z.1) (p, q)) ^ 2) =
      (∑ i, (diff F i A p) ^ 2) + ∑ j, (diff G j B q) ^ 2 := by
  simp only [Fintype.sum_sum_type, diff_prod_sub_inl, diff_prod_sub_inr, neg_sq]

end Product

section Phase

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} [SFinite μ] [Fintype ι]

/-- The phase of the boundary-volume pairing, with no unit-length or support conditions. -/
theorem sum_sq_diff_prod_inner_sub (F : Frame μ ι) (p q v : X) :
    (∑ i, (diff (F.prod F) i (fun z => ⟪z.2 - z.1, v⟫) (p, q)) ^ 2) =
      (∑ i, (diff F i (fun x => ⟪x, v⟫) p) ^ 2) +
        ∑ i, (diff F i (fun x => ⟪x, v⟫) q) ^ 2 := by
  simp only [inner_sub_left]
  exact sum_sq_diff_prod_sub F F (innerSLFlip ℝ v) (innerSLFlip ℝ v) p q

/-- Reduce the regularity test to a lower bound on the sum of the two individual
energies. The amplitude support still restricts the pair jointly. -/
theorem regular_prod_inner_sub_iff (F : Frame μ ι) (S T : Set X) (η : ℝ)
    (a : X × X → ℂ) (v : X) :
    regular (F.prod F) (S ×ˢ T) η a (fun z => ⟪z.2 - z.1, v⟫) ↔
      ∀ p ∈ S, ∀ q ∈ T, (p, q) ∈ tsupport a →
        η ≤ (∑ i, (diff F i (fun x => ⟪x, v⟫) p) ^ 2) +
          ∑ i, (diff F i (fun x => ⟪x, v⟫) q) ^ 2 := by
  constructor
  · intro h p hp q hq ha
    rw [← sum_sq_diff_prod_inner_sub]
    exact h (p, q) ⟨hp, hq⟩ ha
  · rintro h ⟨p, q⟩ ⟨hp, hq⟩ ha
    rw [sum_sq_diff_prod_inner_sub]
    exact h p hp q hq ha

end Phase

section Integrals

variable {X Y E : Type*}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  [NormedAddCommGroup E] {f : X × Y → E}

/-- For example, take the two compact sets to be spheres carrying the measures.
Only continuity on their product is needed. -/
theorem integrable_prod_of_ae_mem_compact {S : Set X} {T : Set Y}
    (hS : IsCompact S) (hT : IsCompact T)
    (hμ : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ y ∂ν, y ∈ T) (hf : ContinuousOn f (S ×ˢ T)) :
    Integrable f (μ.prod ν) := by
  have h : IntegrableOn f (S ×ˢ T) (μ.prod ν) := hf.integrableOn_compact (hS.prod hT)
  rwa [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_eq_self_of_ae_mem hμ,
    Measure.restrict_eq_self_of_ae_mem hν] at h

/-- Compact support is required of each measure. The integrand may grow off the support. -/
theorem integrable_prod_of_isCompact_support
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (hf : Continuous f) :
    Integrable f (μ.prod ν) :=
  integrable_prod_of_ae_mem_compact hμ hν Measure.support_mem_ae Measure.support_mem_ae
    hf.continuousOn

variable [NormedSpace ℝ E]

/-- Fubini with the second variable integrated first. -/
theorem integral_prod_of_isCompact_support
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (hf : Continuous f) :
    (∫ z, f z ∂μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f (integrable_prod_of_isCompact_support hμ hν hf)

/-- Fubini with the first variable integrated first. -/
theorem integral_prod_symm_of_isCompact_support
    (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (hf : Continuous f) :
    (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν :=
  integral_prod_symm f (integrable_prod_of_isCompact_support hμ hν hf)

end Integrals

/-- The complex oscillatory integral in the form used by `uniform`. Continuity
of the amplitude suffices for this change of integration order at every scale. -/
theorem integral_prod_inner_sub {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : IsCompact μ.support) {a : X × X → ℂ} (ha : Continuous a)
    (R : ℝ) (v : X) :
    (∫ z, a z * Complex.exp ((↑(R * ⟪z.2 - z.1, v⟫) : ℂ) * Complex.I) ∂μ.prod μ) =
      ∫ p, ∫ q, a (p, q) * Complex.exp ((↑(R * ⟪q - p, v⟫) : ℂ) * Complex.I) ∂μ ∂μ := by
  apply integral_prod_of_isCompact_support hμ hμ
  fun_prop

end Orbit
end Gap
