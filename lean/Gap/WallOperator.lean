-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Profile
public import Gap.Partition
public import Gap.Slab
public import Gap.WallPair
public import Gap.Pairing

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d k : ℕ} {U : Set (Space d)} {W : Boundary d} {δ η α : ℝ}

/-- Gauss–Green on constant directions times a smooth exponential. -/
def GaussGreen (U : Set (Space d)) (W : Boundary d) (α : ℝ) : Prop :=
  ∀ z : Space d, (∫ x, (⟪z,W.N x⟫ : ℂ) * Complex.exp ((⟪z,x⟫ : ℂ)*Complex.I) ∂W.measure α) =
    Complex.I * (‖z‖:ℂ)^2 * indicatorTransform U z

theorem GaussGreen.kernel_eq (h : GaussGreen U W α) (p q : Space d)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    kernel U p q = cutWall (W.measure α) W.N (fun _ => 1) p q := by
  rw [kernel, boundary_identity hp hq (h (q-p)), ← integral_div, cutWall]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp [div_mul_eq_mul_div]

theorem continuous_cutWall {σ : Measure (Space d)} [IsFiniteMeasure σ]
    {N : Space d → Space d} (hN : Measurable N) (hu : ∀ x, ‖N x‖ = 1) {b : ℝ → ℝ}
    (hb : Continuous b) :
    Continuous (fun t : Space d × Space d => cutWall σ N b t.1 t.2) := by
  let F (t : Space d × Space d) (n : Space d) :=
    (⟪t.2 - t.1, n⟫ : ℂ) / (2 * Complex.I) *
      (b ⟪t.1,n⟫ : ℂ) * (b ⟪t.2,n⟫ : ℂ)
  have hf : Continuous (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C,hC⟩ := ((isCompact_closedBall t 1).prod
    (isCompact_sphere (0 : Space d) 1)).exists_bound_of_continuousOn hf.continuousOn
  unfold cutWall
  refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun p => (integrable_cutWall_integrand hN.aemeasurable
      (ae_of_all _ hu) hb p.1 p.2).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds t zero_lt_one] with p hp
    exact ae_of_all _ fun x => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hC (p,N x) ⟨hp, by simp [hu]⟩
  · exact ae_of_all _ fun x => by fun_prop

abbrev SphereOp (d : ℕ) := Density (surface d) →L[ℂ] Density (surface d)

def Acts (A : SphereOp d) (σ : Measure (Space d)) (N : Space d → Space d) (b : ℝ → ℝ) :
    Prop := ∀ f, ∀ᵐ p ∂surface d, A f p = ∫ q, cutWall σ N b p q * f q ∂surface d

theorem wall_row {σ : Measure (Space d)} [IsFiniteMeasure σ] {b : ℝ → ℝ}
    (W : Boundary d) (hb : Continuous b) (f : Density (surface d)) (p : Space d) :
    Integrable (fun q => cutWall σ W.N b p q * f q) (surface d) := by
  have hwall := continuous_cutWall (σ := σ) W.normal W.unit hb
  have hpair : Continuous (fun q : Space d => (p,q)) := continuous_const.prodMk continuous_id
  have hc := hwall.comp hpair
  change Continuous (fun q => cutWall σ W.N b p q) at hc
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Space d) 1).exists_bound_of_continuousOn hc.continuousOn
  refine (((Lp.memLp f).integrable one_le_two).norm.const_mul C).mono'
    (hc.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable) ?_
  filter_upwards [surface_norm d] with q hq
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC q (by simpa [Metric.mem_sphere] using hq)) (norm_nonneg _)

theorem sum_acts (P : W.Pieces δ η k) (b : ℝ → ℝ) (hb : Continuous b)
    (A : Fin k → SphereOp d) (h : ∀ i, Acts (A i) ((W.measure α).restrict (P.part i)) W.N b) :
    Acts (∑ i, A i) ((W.measure α).restrict P.kept) W.N b := by
  intro f
  have happ (s : Finset (Fin k)) : (∑ i ∈ s, A i) f = ∑ i ∈ s, A i f := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact congrArg (A i f + ·) ih
  rw [happ]
  filter_upwards [ae_all_iff.mpr (fun i => h i f),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => A i f)] with p hp hs
  have hcut (q : Space d) :
      cutWall ((W.measure α).restrict P.kept) W.N b p q =
        ∑ i, cutWall ((W.measure α).restrict (P.part i)) W.N b p q := by
    unfold cutWall Boundary.Pieces.kept
    exact integral_iUnion_fintype P.measurable P.disjoint fun _ =>
      (integrable_cutWall_integrand (σ := W.measure α) W.normal.aemeasurable (ae_of_all _ W.unit) hb p q).integrableOn
  have hi (i : Fin k) (_ : i ∈ Finset.univ) :=
    wall_row (σ := (W.measure α).restrict (P.part i)) W hb f p
  simp_rw [hcut, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ hi]
  exact hs.trans (Finset.sum_congr rfl fun i _ => hp i)

/-- Common norm and kernel action for any fixed number of admissible pieces,
independent of the set, its size or its dilation. -/
def PatchBound (d : ℕ) (α : ℝ) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ < 1/8 → ∀ w : Window δ, ∀ k : ℕ,
    ∃ M : ℝ, 0 < M ∧ ∀ W : Boundary d, ∀ η : ℝ, ∀ P : W.Pieces δ η k,
      ∃ A : SphereOp d, ‖A‖ ≤ M ∧ Acts A ((W.measure α).restrict P.kept) W.N w.b

end Gap
