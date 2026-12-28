-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.GraphBase

/-!
# Dirichlet integration by parts in the graph space

The energy pairs a smooth jet with a zero-trace jet through the residual `Δ f + f`.
In particular this pairing vanishes for the Helmholtz waves in the index argument.
No trace operator or boundary regularity is needed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ContDiff ComplexConjugate Laplacian
namespace Gap
namespace Graph

variable {d : ℕ} {U : Set (Space d)}

/-- Jets of smooth functions with compact support contained in `U`. Take closure in `H U`. -/
def core (U : Set (Space d)) : Set (H U) :=
  {z | ∃ g : Space d → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
    Jet U g z.val}

variable {f g : Space d → ℂ}

private noncomputable def dirDeriv (v : Space d) (f : Space d → ℂ) (p : Space d) : ℂ :=
  fderiv ℝ f p v

private lemma dirDeriv_C1 (hf : ContDiff ℝ 2 f) (v : Space d) :
    ContDiff ℝ 1 (dirDeriv v f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma dirDeriv_continuous (hf : ContDiff ℝ 1 f) (v : Space d) :
    Continuous (dirDeriv v f) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Evaluating the derivative at a fixed vector is a continuous real linear map. -/
private lemma dirDeriv_twice (hf : ContDiff ℝ 2 f) (v p : Space d) :
    dirDeriv v (dirDeriv v f) p = iteratedFDeriv ℝ 2 f p ![v, v] := by
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable_one
  have h := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp p (hD p).hasFDerivAt
  rw [iteratedFDeriv_two_apply]
  have hv := congrArg (fun L : Space d →L[ℝ] ℂ => L v) h.fderiv
  exact hv

private lemma laplacian_eq_sum_dirDeriv (hf : ContDiff ℝ 2 f) (p : Space d) :
    (Δ f) p = ∑ i : Fin d, dirDeriv (EuclideanSpace.single i 1)
      (dirDeriv (EuclideanSpace.single i 1) f) p := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, dirDeriv_twice hf]

private lemma laplacian_continuous (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  rw [show Δ f = _ from funext (laplacian_eq_sum_dirDeriv hf)]
  exact continuous_finsetSum _ fun i _ => dirDeriv_continuous (dirDeriv_C1 hf _) _

private lemma integrable_pair (hf : Continuous f) (hg : Continuous g)
    (hc : HasCompactSupport g) :
    Integrable (fun p => conj (f p) * g p) volume :=
  ((Complex.continuous_conj.comp hf).mul hg).integrable_of_hasCompactSupport
    (hc.mul_left (f := fun p => conj (f p)))

private lemma setIntegral_pair (f : Space d → ℂ) (hs : tsupport g ⊆ U) :
    (∫ p in U, conj (f p) * g p) = ∫ p, conj (f p) * g p := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro p hp
  rw [image_eq_zero_of_notMem_tsupport (show p ∉ tsupport g from fun h => hp (hs h)), mul_zero]

/-- Only the test function needs compact support. Both products vanish off its
topological support, so whole-space integration by parts applies on `U`. -/
private lemma integral_dirDeriv_right (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) (v : Space d) :
    (∫ p in U, conj (f p) * dirDeriv v g p) =
      -(∫ p in U, conj (dirDeriv v f p) * g p) := by
  have hd : tsupport (dirDeriv v g) ⊆ U := (tsupport_fderiv_apply_subset ℝ v).trans hs
  rw [setIntegral_pair f hd, setIntegral_pair _ hs]
  -- Conjugate multiplication is bilinear over the real scalars of the derivative.
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    (f := f) (g := g) (v := v)
    (integrable_pair (dirDeriv_continuous hf v) hg.continuous hc)
    (integrable_pair hf.continuous (dirDeriv_continuous hg v) (hc.fderiv_apply ℝ v))
    (integrable_pair hf.continuous hg.continuous hc)
    (fun p _ => hf.differentiable_one p)
    (fun p _ => hg.differentiable_one p)

private lemma mode_inner_of_ae (u w : Mode U)
    (hu : ∀ᵐ p ∂volume.restrict U, u p = f p)
    (hw : ∀ᵐ p ∂volume.restrict U, w p = g p) :
    inner ℂ u w = ∫ p in U, conj (f p) * g p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hw] with p hp hq
  rw [hp, hq, RCLike.inner_apply']

private lemma energy_split (x y : H U) :
    energy x y = inner ℂ (J U x) (J U y) -
      ∑ i, inner ℂ (grad x.val i) (grad y.val i) := by
  have h : inner ℂ x y = inner ℂ (J U x) (J U y) +
      ∑ i, inner ℂ (grad x.val i) (grad y.val i) := rfl
  rw [energy, h]
  ring

/-- The graph coordinates agree with the classical derivatives only almost everywhere.
Replace their representatives separately in each inner product before summing. -/
private lemma sum_grad_inner (hf : ContDiff ℝ 2 f) {x y : H U} (hx : Jet U f x.val)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U)
    (hy : Jet U g y.val) :
    (∑ i, inner ℂ (grad x.val i) (grad y.val i)) =
      -(∫ p in U, conj ((Δ f) p) * g p) := by
  let e : Fin d → Space d := fun i => EuclideanSpace.single i 1
  let A : Fin d → Space d → ℂ := fun i p =>
    conj (dirDeriv (e i) (dirDeriv (e i) f) p) * g p
  have hi (i : Fin d) : Integrable (A i) (volume.restrict U) :=
    (integrable_pair (dirDeriv_continuous (dirDeriv_C1 hf (e i)) (e i))
      hg.continuous hc).integrableOn
  calc
    _ = ∑ i, -(∫ p in U, A i p) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (mode_inner_of_ae (f := dirDeriv (e i) f) (g := dirDeriv (e i) g)
        _ _ (hx.deriv i) (hy.deriv i)).trans
          (integral_dirDeriv_right (dirDeriv_C1 hf (e i)) hg hc hs (e i))
    _ = -(∫ p in U, ∑ i, A i p) := by
      rw [integral_finsetSum _ (fun i _ => hi i), Finset.sum_neg_distrib]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        simp only [laplacian_eq_sum_dirDeriv hf, map_sum, Finset.sum_mul, A, e]

/-- On the core the compactly supported test function removes all boundary terms.
This step needs no boundedness or regularity of the set. -/
theorem energy_eq_integral_of_mem_core (f : Space d → ℂ) (hf : ContDiff ℝ 2 f)
    (x : H U) (hx : Jet U f x.val) (y : H U) (hy : y ∈ core U) :
    energy x y = ∫ p in U, conj ((Δ f) p + f p) * J U y p := by
  obtain ⟨g, hg, hc, hs, hgy⟩ := hy
  have hv : ∀ᵐ p ∂volume.restrict U, J U y p = g p := hgy.value
  have h1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  rw [energy_split, sum_grad_inner hf hx h1 hc hs hgy,
    mode_inner_of_ae (f := f) (g := g) (J U x) (J U y) hx.value hv,
    sub_neg_eq_add, add_comm,
    ← integral_add (integrable_pair (laplacian_continuous hf) hg.continuous hc).integrableOn
      (integrable_pair hf.continuous hg.continuous hc).integrableOn]
  apply integral_congr_ae
  filter_upwards [hv] with p hp
  rw [hp, map_add, add_mul]

/-- The integral is a continuous functional of the jet via the L² value projection. -/
private lemma continuous_pair_J (h : MemLp f 2 (volume.restrict U)) :
    Continuous (fun y : H U => ∫ p in U, conj (f p) * J U y p) := by
  have he (y : H U) : (∫ p in U, conj (f p) * J U y p) =
      inner ℂ (h.toLp f) (J U y) :=
    (mode_inner_of_ae (f := f) (g := J U y) _ _ h.coeFn_toLp
      (Eventually.of_forall fun _ => rfl)).symm
  simp_rw [he]
  exact continuous_const.inner (J U).continuous

/-- Dirichlet integration by parts for a C² jet against zero-trace data.
Boundedness makes the continuous function `Δ f + f` square integrable.
The zero-trace hypothesis is exactly graph-norm approximation by core jets. -/
theorem energy_eq_integral_of_mem_closure_core (hU : Domain U)
    (f : Space d → ℂ) (hf : ContDiff ℝ 2 f) (x : H U) (hx : Jet U f x.val)
    (y : H U) (hy : y ∈ closure (core U)) :
    energy x y = ∫ p in U, conj ((Δ f) p + f p) * J U y p := by
  have hc : Continuous (fun p => (Δ f) p + f p) :=
    (laplacian_continuous hf).add hf.continuous
  have h2 : MemLp (fun p => (Δ f) p + f p) 2 (volume.restrict U) := by
    apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    exact ((hc.norm.pow 2).continuousOn.integrableOn_compact
      hU.bounded.isCompact_closure).mono_set subset_closure
  have hE : Continuous (energy x) := by
    unfold energy
    fun_prop
  have he : EqOn (energy x) (fun z : H U =>
      ∫ p in U, conj ((Δ f) p + f p) * J U z p) (core U) :=
    fun z hz => energy_eq_integral_of_mem_core f hf x hx z hz
  exact he.closure hE (continuous_pair_J h2) hy

end Graph
end Gap
