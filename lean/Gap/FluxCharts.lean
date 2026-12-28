-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Coordinate
public import Gap.FluxInverse
public import Gap.Profile
public import Gap.CapGeometry

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

open Metric
variable {d : ℕ}

theorem flux_inversion (d : ℕ) :
    flux d = ∫ z, fluxCosineBundle (d - 1) radial window₀.b z := by
  have hw : ContDiff ℝ ∞ radial := annularBump.contDiff.comp (contDiff_id.pow 2)
  exact halfSpaceFlux_eq_integral_fluxCosineBundle (d - 1) hw window₀.smooth
    (fun r hr hlt => by
      by_contra hne
      exact (not_le.mpr hlt) (radial_support hr hne).1)
    window₀.vanish window₀.even

theorem integral_cap {m : ℕ} (h : Space m → ℝ) (hh : Measurable h)
    (f : Space m → ℝ) :
    (∫ p, f p ∂capMeasure {y | ‖y‖ < 1} (fun y => 1 / |h y|)) =
      ∫ p in ball (0 : Space m) 1, (1 / |h p|) * f p := by
  unfold capMeasure
  have hw : Measurable (fun y => 1 / |h y|) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul
    hw.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : ball (0 : Space m) 1 = {y | ‖y‖ < 1} := by ext; simp [Metric.mem_ball]
  rw [he]
  apply integral_congr_ae
  filter_upwards with p
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (1:ℝ)/|h p|),smul_eq_mul]

namespace SphereFrame

variable (e : SphereFrame d)

theorem hemisphere_integral (ha : e.HemisphereArea) (f : Space d → ℝ)
    (hf : Continuous f) (hz : ∀ x, ⟪x,e.axis⟫ = 0 → f x = 0) :
    (∫ x, f x ∂surface d) =
      ∑ s : Bool, ∫ y in ball (0 : Space (d-1)) 1,
        (1 / |fluxSignedHeight s y|) * f (e.graph (fluxSignedHeight s) y) := by
  let S := {p : Space d | 0 < ⟪p,e.axis⟫}
  let T := {p : Space d | ⟪p,e.axis⟫ < 0}
  have hs : MeasurableSet S := (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have ht : MeasurableSet T := (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hst : Disjoint S T := disjoint_left.mpr fun x hp hq => (lt_asymm (show 0 < ⟪x,e.axis⟫ from hp) hq)
  have hi : Integrable f (surface d) := by
    obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Space d) 1).exists_bound_of_continuousOn hf.continuousOn
    exact Integrable.of_bound hf.aestronglyMeasurable M ((surface_norm d).mono
      fun p hp => hM p (by simpa [mem_sphere] using hp))
  have hzero : ∀ x ∉ S ∪ T, f x = 0 := by
    intro x hx
    apply hz
    exact le_antisymm (not_lt.mp fun h => hx (Or.inl h)) (not_lt.mp fun h => hx (Or.inr h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    setIntegral_union hst ht hi.integrableOn hi.integrableOn, Fintype.sum_bool]
  have hneg : Measurable (fun y : Space (d-1) => -upper y) := measurable_upper.neg
  have hp := ha
  unfold HemisphereArea at hp
  have hn := ha.lower
  change (∫ x, f x ∂(surface d).restrict {p | 0 < ⟪p,e.axis⟫}) +
    (∫ x, f x ∂(surface d).restrict {p | ⟪p,e.axis⟫ < 0}) = _
  rw [hp,hn,integral_map (e.measurable_graph measurable_upper).aemeasurable hf.aestronglyMeasurable,
    integral_map (e.measurable_graph hneg).aemeasurable hf.aestronglyMeasurable,
    integral_cap _ measurable_upper, integral_cap _ hneg]
  rfl

def density (n z p q : Space d) :=
  pairingFieldAmplitude radial window₀.b n p q * Real.cos ⟪q-p,z⟫ * ⟪q-p,n⟫

theorem density_chart (s t : Bool) (p q z : Space (d-1)) :
    (1 / |fluxSignedHeight s p|) * ((1 / |fluxSignedHeight t q|) *
      density e.axis (e.point (z,0)) (e.graph (fluxSignedHeight s) p)
        (e.graph (fluxSignedHeight t) q)) =
    fluxAmplitude radial window₀.b s t p q * Real.cos ⟪q-p,z⟫ := by
  let u := fluxSignedHeight s p
  let v := fluxSignedHeight t q
  let P := e.point (p,u)
  let Q := e.point (q,v)
  have hsub : Q - P = e.point (q-p,v-u) := by
    unfold Q P point
    rw [← map_sub]
    rfl
  have hnorm : ‖Q - P‖ = Real.sqrt (‖q-p‖^2 + (v-u)^2) := by
    rw [hsub, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_point]
    simp [sq]
  have hdot : ⟪Q-P,e.point (z,0)⟫ = ⟪q-p,z⟫ := by
    rw [hsub,inner_point]; simp [real_inner_comm]
  unfold density pairingFieldAmplitude fluxAmplitude graph
  change (1 / |u|) * ((1 / |v|) *
    (radial ‖Q-P‖ * ⟪Q-P,e.axis⟫ * window₀.b ⟪P,e.axis⟫ * window₀.b ⟪Q,e.axis⟫ / 4 *
      Real.cos ⟪Q-P,e.point (z,0)⟫ * ⟪Q-P,e.axis⟫)) =
    (v-u)^2 / (4 * |u| * |v|) * radial (Real.sqrt (‖q-p‖^2 + (v-u)^2)) *
      window₀.b u * window₀.b v * Real.cos ⟪q-p,z⟫
  rw [hnorm,hdot,inner_sub_left, show ⟪P,e.axis⟫ = u from e.inner_axis _,
    show ⟪Q,e.axis⟫ = v from e.inner_axis _]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end SphereFrame
end Gap
