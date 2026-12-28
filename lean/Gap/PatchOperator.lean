-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.WallOperator
public import Gap.SurfaceForm

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d k : ℕ} {W : Boundary d} {δ η α : ℝ}

def Window.amplitude (w : Window δ) : SurfaceForm.Amplitude δ where
  a := w.b
  smooth := w.smooth
  bound t _ := by rw [abs_of_nonneg (w.bounds t).1]; exact (w.bounds t).2
  zero := w.vanish

def growthConstant (d : ℕ) (α : ℝ) := α * (FixedPatch.areaConstant d).toReal

theorem Boundary.Pieces.growth (P : W.Pieces δ η k) (hδ : 0 < δ) (hδ' : δ < 1/8)
    (hα : 0 < α) (i : Fin k) (x : Space d) (r : ℝ) (hr : 0 < r) :
    ((W.measure α).restrict (P.part i)).real (Metric.ball x r) ≤
      growthConstant d α * r^(d-1) := by
  have hsub : P.part i ∩ Metric.ball x r ⊆ W.B :=
    inter_subset_left.trans ((Set.subset_iUnion P.part i).trans P.subset)
  rw [Measure.real_def, Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_comm,
    W.measure_piece α ((P.measurable i).inter Metric.isOpen_ball.measurableSet) hsub]
  have hle := mul_le_mul_right (P.part_growth hδ hδ' i x hr) (ENNReal.ofReal α)
  have hfin := FixedPatch.areaConstant_lt_top d
  have ht := ENNReal.toReal_mono (by finiteness) hle
  simpa only [growthConstant, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le,
    ENNReal.toReal_ofReal (pow_nonneg hr.le (d-1)),mul_assoc] using ht

def Boundary.Pieces.patch (P : W.Pieces δ η k) (hδ : 0 < δ) (hδ' : δ < 1/8)
    (hα : 0 < α) (i : Fin k) :
    SurfaceForm.Patch ((W.measure α).restrict (P.part i)) δ (growthConstant d α) (d-1) where
  N := W.N
  meas := W.normal
  unit := ae_of_all _ W.unit
  chord := by
    filter_upwards [ae_restrict_mem (P.measurable i)] with x hx
    filter_upwards [ae_restrict_mem (P.measurable i)] with y hy
    rw [← neg_sub y x, inner_neg_right, abs_neg]
    exact P.flat i x hx y hy
  ball := P.growth hδ hδ' hα i

theorem patch_bound (hα : 0 < α) (hphase : SurfaceForm.NonstationaryPhase (surface d)) :
    PatchBound d α := by
  intro δ hδ hδ' w k
  obtain ⟨M,hM,h⟩ := SurfaceForm.uniform_commutator_bound (surface_norm d)
    hphase hδ w.amplitude (d-1)
  let G := growthConstant d α
  have hG : 0 ≤ G := mul_nonneg hα.le ENNReal.toReal_nonneg
  refine ⟨1 + k * (M * (2 * G)),by positivity,?_⟩
  intro W η P
  let A := fun i => (P.patch hδ hδ' hα i).commutator w.amplitude (surface d)
  refine ⟨∑ i, A i, ?_, sum_acts P w.b w.smooth.continuous A ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    have hh : ∑ i, ‖A i‖ ≤ ∑ _ : Fin k, M * (2*G) :=
      Finset.sum_le_sum fun i _ => h (P.patch hδ hδ' hα i)
    simpa using hh.trans (le_add_of_nonneg_left zero_le_one)
  · exact fun i => (P.patch hδ hδ' hα i).commutator_apply w.amplitude (surface_norm d)

end Gap
