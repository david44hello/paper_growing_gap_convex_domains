-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.FluxCharts

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

open Metric
variable {d : ℕ}

namespace SphereFrame

variable (e : SphereFrame d)

private theorem sphere_integrable {Y : Type} [NormedAddCommGroup Y]
    {f : Space d → Y} (hf : Continuous f) : Integrable f (surface d) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Space d) 1).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C ((surface_norm d).mono
    fun p hp => hC p (by simpa [mem_sphere] using hp))

private theorem integral_sphere_cont {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (f : Space d → Space d → Y) (hf : Continuous f.uncurry) :
    Continuous (fun p => ∫ q, f p q ∂surface d) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨C,hC⟩ := ((isCompact_closedBall p 1).prod
    (isCompact_sphere (0 : Space d) 1)).exists_bound_of_continuousOn hf.continuousOn
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun x => (hf.comp (show Continuous (fun q : Space d => (x,q)) from
      continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds p zero_lt_one] with x hx
    exact (surface_norm d).mono fun q hq => hC (x,q) ⟨hx,by simpa [mem_sphere] using hq⟩
  · exact ae_of_all _ fun q => (hf.comp (show Continuous (fun x : Space d => (x,q)) from
      continuous_id.prodMk continuous_const)).continuousAt

private theorem continuous_coeff (n z : Space d) {w b : ℝ → ℝ} (hw : Continuous w)
    (hb : Continuous b) : Continuous (fun t : Space d × Space d =>
      pairingFieldAmplitude w b n t.1 t.2 * Real.cos ⟪t.2-t.1,z⟫) := by
  unfold pairingFieldAmplitude
  fun_prop

set_option maxHeartbeats 750000 in
theorem field_component (n z : Space d) :
    ⟪pairingField (surface d) radial window₀.b n z,n⟫ =
      ∫ p, ∫ q, density n z p q ∂surface d ∂surface d := by
  let f := fun p q : Space d => (pairingFieldAmplitude radial window₀.b n p q *
      Real.cos ⟪q-p,z⟫) • (q-p)
  have hf : Continuous f.uncurry :=
    (continuous_coeff n z radial_cont window₀.smooth.continuous).smul
      (continuous_snd.sub continuous_fst)
  change ⟪∫ p, ∫ q, f p q ∂surface d ∂surface d,n⟫ = _
  rw [real_inner_comm, ← integral_inner (sphere_integrable (integral_sphere_cont f hf))]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  have hc := hf.comp (show Continuous (fun q : Space d => (p,q)) from
    continuous_const.prodMk continuous_id)
  change Continuous (f p) at hc
  dsimp only
  rw [← integral_inner (sphere_integrable hc)]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  dsimp [f,density]
  rw [real_inner_smul_right,real_inner_comm n]

set_option maxHeartbeats 950000 in
theorem field_chart (ha : e.HemisphereArea) (z : Space (d-1)) :
    ⟪pairingField (surface d) radial window₀.b e.axis (e.point (z,0)), e.axis⟫ =
      fluxCosineBundle (d-1) radial window₀.b z := by
  let F := density e.axis (e.point (z,0))
  have hF : Continuous F.uncurry :=
    (continuous_coeff e.axis (e.point (z,0)) radial_cont window₀.smooth.continuous).mul
      ((continuous_snd.sub continuous_fst).inner continuous_const)
  have hzero : window₀.b 0 = 0 := window₀.vanish 0 (by norm_num)
  have hright (p) : ∀ q, ⟪q,e.axis⟫ = 0 → F p q = 0 := by
    intro q hq
    simp [F,density,pairingFieldAmplitude,hq,hzero]
  have hleft : ∀ p, ⟪p,e.axis⟫ = 0 → (∫ q, F p q ∂surface d) = 0 := by
    intro p hp
    simp [F,density,pairingFieldAmplitude,hp,hzero]
  have hc (p : Space d) : Continuous (F p) := by
    have hh := hF.comp (show Continuous (fun q : Space d => (p,q)) from
      continuous_const.prodMk continuous_id)
    exact hh
  rw [field_component, fluxCosineBundle_eq_ball, e.hemisphere_integral ha _
    (integral_sphere_cont F hF) hleft]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp_rw [fun p => e.hemisphere_integral ha (F p) (hc p) (hright p), Finset.mul_sum]
  unfold F
  simp_rw [← integral_const_mul, e.density_chart]
  rw [integral_finsetSum]
  intro t _
  have hw : ContDiff ℝ ∞ radial := annularBump.contDiff.comp (contDiff_id.pow 2)
  have ha' := contDiff_fluxAmplitude (m := d-1) hw window₀.smooth
    (fun r hr hlt => by
      by_contra hne
      exact hlt.not_ge (radial_support hr hne).1) window₀.vanish s t
  have hi : Continuous (fun x : Space (d-1) × Space (d-1) =>
      fluxAmplitude radial window₀.b s t x.1 x.2 * Real.cos ⟪x.2-x.1,z⟫) :=
    ha'.continuous.mul (by fun_prop)
  have hint := hi.continuousOn.integrableOn_compact (μ := volume)
    ((isCompact_closedBall (0 : Space (d-1)) 1).prod (isCompact_closedBall (0 : Space (d-1)) 1))
  have hh := hint.mono_set (Set.prod_mono (show ball (0:Space (d-1)) 1 ⊆ closedBall 0 1 from ball_subset_closedBall)
    (show ball (0:Space (d-1)) 1 ⊆ closedBall 0 1 from ball_subset_closedBall))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hh
  exact hh.integral_prod_left

end SphereFrame
end Gap
