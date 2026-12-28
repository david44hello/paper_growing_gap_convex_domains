-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.OrbitSum
public import Gap.OrbitIBP
public import Gap.SphereMotion
public import Gap.SphereDouble
public import Gap.DoubleBound
public import Gap.SurfaceForm

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

namespace Orbit
open Metric
variable {d : ℕ}

private theorem compact_bound {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {K : Set P} {S : Set X} (hK : IsCompact K) (hS : IsCompact S)
    {f : P × X → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ x ∈ S, ‖f (p,x)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (hK.prod hS).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0,le_max_right _ _, fun p hp x hx => (hC _ ⟨hp,hx⟩).trans (le_max_left _ _)⟩

theorem uniform_decay {P X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
    {μ : Measure X} [IsFiniteMeasure μ] (F : Frame μ ι)
    {S : Set X} (hS : IsCompact S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    {K : Set P} (hK : IsCompact K) {a : P × X → ℂ} {φ : P × X → ℝ}
    (ha : ContDiff ℝ ∞ a) (hφ : ContDiff ℝ ∞ φ) : uniform F S K a φ :=
  uniform_of_ibp F hS hμ hK ha hφ (fun i _ _ hf hg => ibp F hS hμ i hf hg)

private theorem sphere_ae (d : ℕ) : ∀ᵐ p ∂surface d, p ∈ sphere 0 1 :=
  by simpa only [Metric.mem_sphere, dist_zero_right] using surface_norm d

private theorem tsupport_cast {X : Type*} [TopologicalSpace X] (a : X → ℝ) :
    tsupport (fun x => (a x : ℂ)) ⊆ tsupport a :=
  closure_mono fun x hx he => hx (by simp [show a x = 0 from he])

theorem single_phase (d : ℕ) : SurfaceForm.NonstationaryPhase (surface d) := by
  intro f hf m η hη
  let S := sphere (0:Space d) 1
  have hs : IsCompact S := isCompact_sphere _ _
  let a := fun t : (Space d × Space d × Space d) × Space d =>
    (f (t.1.1,t.1.2.1,t.2) : ℂ)
  let φ := fun t : (Space d × Space d × Space d) × Space d => ⟪t.2,t.1.2.2⟫
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp
    (hf.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd)))
  have hφ : ContDiff ℝ ∞ φ := contDiff_snd.inner ℝ contDiff_fst.snd.snd
  obtain ⟨C,hC,hb⟩ := uniform_decay (sphereFrame d) hs (sphere_ae d)
    (hs.prod (hs.prod hs)) ha hφ m η hη
  refine ⟨C,hC,?_⟩
  intro u w v hu hw hv hgrad R hR
  have hmem : (u,w,v) ∈ S ×ˢ S ×ˢ S := by simp [S,hu,hw,hv]
  have hreg : regular (sphereFrame d) S η (fun x => a ((u,w,v),x))
      (fun x => φ ((u,w,v),x)) := by
    intro p hp hsup
    have hp' : ‖p‖ = 1 := by simpa [S,mem_sphere] using hp
    have h₁ := hgrad p hp' (tsupport_cast (fun y => f (u,w,y)) hsup)
    exact h₁.trans (by
      dsimp only [φ]
      rw [sphereGradientSum _ _ hp']
      linarith [sq_nonneg ‖v - ⟪v,p⟫ • p‖])
  simpa only [a,φ,SurfaceForm.oscillatory,SurfaceForm.wave,real_inner_smul_right]
    using hb (u,w,v) hmem hreg R hR

theorem double_bound (d : ℕ) : DoubleBound d := by
  intro f hf m
  let S := sphere (0:Space d) 1
  have hs : IsCompact S := isCompact_sphere _ _
  let M := surface d
  have hm : ∀ᵐ p ∂M.prod M, p ∈ S ×ˢ S := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (sphere_ae d),
      Measure.quasiMeasurePreserving_snd.ae (sphere_ae d)] with p hp hq
    exact ⟨hp,hq⟩
  have hK := hs.prod (hs.prod hs)
  let a := fun t : ((Space d × Space d × Space d) × Space d) × (Space d × Space d) =>
    (f (t.1.1,t.2) : ℂ)
  let φ := fun t : ((Space d × Space d × Space d) × Space d) × (Space d × Space d) =>
    ⟪t.2.2 - t.2.1,t.1.2⟫
  have ha : ContDiff ℝ ∞ a := Complex.ofRealCLM.contDiff.comp
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd))
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_snd.snd.sub contDiff_snd.fst).inner ℝ contDiff_fst.snd
  obtain ⟨C,hC,hb⟩ := uniform_decay ((sphereFrame d).prod (sphereFrame d))
    (hs.prod hs) hm (hK.prod hs) ha hφ m 1 one_pos
  obtain ⟨B,hB,hfB⟩ := compact_bound hK (hs.prod hs) hf.continuous
  let B' := ∫ _ : Space d, (∫ _ : Space d, B ∂M) ∂M
  refine ⟨max B' C * 2^m,mul_nonneg (hC.trans (le_max_right _ _)) (by positivity),?_⟩
  intro n u w hn hu hw hgrad z
  have hnuw : (n,u,w) ∈ S ×ˢ S ×ˢ S := by simp [S,hn,hu,hw]
  rw [div_eq_mul_inv,←inv_pow]
  refine SurfaceForm.extend_decay (norm_nonneg z) hC ?_ ?_
  · refine norm_integral_le_of_norm_le (integrable_const _) ?_
    filter_upwards [sphere_ae d] with p hp
    refine norm_integral_le_of_norm_le (integrable_const _) ?_
    filter_upwards [sphere_ae d] with q hq
    rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real]
    exact hfB _ hnuw (p,q) ⟨hp,hq⟩
  intro hz
  have hz' : 0 < ‖z‖ := zero_lt_one.trans_le hz
  let v := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hz')
  have hreg : regular ((sphereFrame d).prod (sphereFrame d)) (S ×ˢ S) 1
      (fun x => a (((n,u,w),v),x)) (fun x => φ (((n,u,w),v),x)) := by
    rintro ⟨p,q⟩ ⟨hp,hq⟩ hsup
    have hp' : ‖p‖ = 1 := by simpa [S,mem_sphere] using hp
    have hq' : ‖q‖ = 1 := by simpa [S,mem_sphere] using hq
    have h₁ := hgrad v p q hv hp' hq' (tsupport_cast (fun y => f ((n,u,w),y)) hsup)
    dsimp only [φ]
    rw [sum_sq_diff_prod_inner_sub,sphereGradientSum p v hp',sphereGradientSum q v hq']
    linarith
  have he := hb ((n,u,w),v) ⟨hnuw,by simpa [S,mem_sphere] using hv⟩ hreg ‖z‖ hz
  have hprod : IsCompact M.support :=
    hs.of_isClosed_subset Measure.isClosed_support (Measure.support_subset_of_isClosed
      isClosed_sphere (sphere_ae d))
  have hac : Continuous (fun t : Space d × Space d => (f ((n,u,w),t):ℂ)) :=
    Complex.continuous_ofReal.comp (hf.continuous.comp (continuous_const.prodMk continuous_id))
  dsimp only [a,φ] at he
  rw [integral_prod_inner_sub hprod hac ‖z‖ v] at he
  have hphase (p : Space d) : ‖z‖ * ⟪p,v⟫ = ⟪p,z⟫ := by
    rw [← real_inner_smul_right,show ‖z‖ • v = z from smul_inv_smul₀ hz'.ne' z]
  simpa only [hphase] using he

end Orbit
end Gap
