-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Slab
public import Gap.Submersion

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {μ : Measure (Space d)}

theorem infinite_density [IsFiniteMeasure μ] (h : μ.support.Infinite) :
    ¬ FiniteDimensional ℂ (Density μ) := by
  classical
  intro hfin
  let k := Module.finrank ℂ (Density μ)
  obtain ⟨s,hs,hk⟩ := h.exists_subset_card_eq (k+1)
  obtain ⟨V,hV,hdis⟩ := s.finite_toSet.t2_separation
  let f := fun i : s => indicatorConstLp (μ := μ) 2
    (hV i.val).2.measurableSet (measure_ne_top μ _) (1:ℂ)
  have hf (i : s) : ∀ᵐ x ∂μ, f i x = (V i).indicator (fun _ => (1:ℂ)) x :=
    indicatorConstLp_coeFn
  have hlin : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have hpos : 0 < μ (V i) :=
      (μ.mem_support_iff_forall _).mp (hs i.property) _ ((hV _).2.mem_nhds (hV _).1)
    have hz : ∀ᵐ x ∂μ, ∑ j, w j * f j x = 0 := by
      have hsum := Lp.coeFn_fun_finsetSum Finset.univ (fun j => w j • f j)
      rw [hw] at hsum
      filter_upwards [hsum,Lp.coeFn_zero ℂ 2 μ,
          ae_all_iff.mpr (fun j => Lp.coeFn_smul (w j) (f j))] with x hx hx0 hwx
      simp only [hx0,hwx,Pi.smul_apply,smul_eq_mul] at hx
      exact hx.symm
    obtain ⟨x,hx,hz',heq⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
      (ae_restrict_of_ae (hz.and (ae_all_iff.mpr hf)))
    rw [Finset.sum_eq_single i] at hz'
    · simpa only [heq i,indicator_of_mem hx,mul_one] using hz'
    · intro j _ hne
      have hn : x ∉ V j := fun hmem =>
        Set.disjoint_left.mp (hdis j.property i.property
          (fun hji => hne (Subtype.ext hji))) hmem hx
      rw [heq j,indicator_of_notMem hn,mul_zero]
    · simp
  have hcard : s.card ≤ k := by simpa [k] using hlin.fintype_card_le_finrank
  omega

theorem support_of_domination [IsFiniteMeasure μ] (hd : 2 ≤ d) {z : Space d} {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c)
    (h : ENNReal.ofReal c • volume.restrict (Metric.ball z r) ≤ diffMeasure μ) :
    μ.support.Infinite := by
  classical
  let : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [Space]; omega)
  intro hfin
  let D := fun t : Space d × Space d => t.2 - t.1
  let S := D '' (μ.support ×ˢ μ.support)
  have hS : S.Finite := (hfin.prod hfin).image D
  have hp : ∀ᵐ t ∂μ.prod μ, D t ∈ S := by
    have hmem : ∀ᵐ x ∂μ, x ∈ μ.support := μ.support_mem_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hmem,
      Measure.quasiMeasurePreserving_snd.ae hmem] with t ht hu
    exact mem_image_of_mem _ ⟨ht,hu⟩
  have him : ∀ᵐ z ∂diffMeasure μ, z ∈ S :=
    (ae_map_iff (measurable_snd.sub measurable_fst).aemeasurable
      (p := fun z => z ∈ S) hS.measurableSet).mpr hp
  have hz : diffMeasure μ Sᶜ = 0 := him
  have hn := h Sᶜ
  rw [hz,smul_apply,smul_eq_mul,Measure.restrict_apply hS.measurableSet.compl,
    inter_comm,← Set.sdiff_eq, measure_sdiff_null (hS.measure_zero volume)] at hn
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' (Metric.measure_ball_pos volume z hr).ne')
    (nonpos_iff_eq_zero.mp hn)

theorem Directions.infinite (hd : 2 ≤ d) (h : Directions μ) : ¬ FiniteDimensional ℂ (Density μ) := by
  let : IsFiniteMeasure μ := h.finite
  apply infinite_density
  have hcaps (v : Space d) (hv : ‖v‖ = 1) (τ : ℝ) (ht : 0 < τ) (ht' : τ < 1/4) :
      (caps v τ).support.Infinite := by
    obtain ⟨r,c,hr,_,hc,hdom⟩ := caps_pushforward hd (submersionInput hd) ht ht'
    exact support_of_domination hd hr hc (hdom v hv)
  rcases h with rfl | ⟨v,τ,hv,ht,ht',rfl⟩
  · obtain ⟨v,hv,_⟩ := unit_perp hd (0 : Space d)
    exact (hcaps v hv (1/8) (by norm_num) (by norm_num)).mono
      (Measure.support_mono (Measure.restrict_le_self))
  · exact hcaps v hv τ ht ht'

end Gap
