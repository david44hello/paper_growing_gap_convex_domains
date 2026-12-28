-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Translate
public import Gap.UnitInputs

/-!
# Dirichlet modes for the slab estimate

The weak eigenvectors, their restricted L² values and the heat semigroup
come from the same basis in `HeatDomain.bounded_spectrum`. The diagonal
identity below uses the action at time one half on this basis. The
integrated trace alone would not identify a local density.
-/

@[expose] public section

open MeasureTheory Filter TauCeti TauCeti.Manifold PaperLib.RiemannianGeometry
open scoped Manifold RealInnerProductSpace HeatDomain

namespace Gap

variable {d : ℕ} {U : Set (Space d)}

/-- Parseval for the real L² row, with its coefficients written as integrals. -/
private theorem real_row_parseval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {K : X → ℝ} (hK : MemLp K 2 μ) :
    HasSum (fun i => ‖∫ y, K y * b i y ∂μ‖ ^ 2) (∫ y, K y * K y ∂μ) := by
  let r := hK.toLp K
  have hr : (r : X → ℝ) =ᵐ[μ] K := hK.coeFn_toLp
  have hnorm : ‖r‖ ^ 2 = ∫ y, K y * K y ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hr] with y hy
    rw [RCLike.inner_apply, conj_trivial, hy]
  rw [← hnorm]
  refine (b.hasSum_norm_inner_sq r).congr_fun fun i => ?_
  have hc : ⟪b i, r⟫ = ∫ y, K y * b i y ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hr] with y hy
    rw [RCLike.inner_apply, conj_trivial, hy]
  rw [hc]

/-- The real-to-complex inclusion and extension by zero preserve the L² norm.
The measure equality is supplied by flat Riemannian volume. -/
private theorem dirichlet_extension (hU : MeasurableSet U)
    {μ : Measure (Space d)} (hμ : μ = volume.restrict U) (f : Lp ℝ 2 μ) :
    MemLp (U.indicator (fun x => (f x : ℂ))) 2 volume ∧
      lpNorm (U.indicator (fun x => (f x : ℂ))) 2 volume = ‖f‖ := by
  subst μ
  have hm := (Lp.memLp f).aestronglyMeasurable
  have hc := Complex.continuous_ofReal.comp_aestronglyMeasurable hm
  have he : eLpNorm (fun x => (f x : ℂ)) 2 (volume.restrict U) =
      eLpNorm (f : Space d → ℝ) 2 (volume.restrict U) :=
    eLpNorm_congr_norm_ae hc hm (.of_forall fun _ => Complex.norm_real _)
  constructor
  · apply (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr
    apply (memLp_two_iff_integrable_sq_norm hc).mpr
    simpa only [Complex.norm_real] using (memLp_two_iff_integrable_sq_norm hm).mp (Lp.memLp f)
  · rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet,
      he, Lp.norm_def]

local notation "dV" => riemannianVolume (𝓡 d) (Space d)

/-- Composition and symmetry identify the squared row norm with the diagonal.
The row is the one for the same domain as the restricted L² space. -/
private theorem half_time_row (h : HeatDomain.RegularData U)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((dV).restrict U))) {x : Space d} (hx : x ∈ U) :
    HasSum (fun i => ‖∫ y in U, HeatDomain.kernel U (1/2) x y * b i y ∂dV‖ ^ 2)
      (HeatDomain.kernel U 1 x x) := by
  have ht : (0 : ℝ) < 1/2 := by norm_num
  have hK : MemLp (fun y => HeatDomain.kernel U (1/2) x y) 2 ((dV).restrict U) := by
    simp_rw [HeatDomain.kernel_eq_domain h]
    exact memLp_domainHeatKernel_right (𝓡 d) h.rank h.opens h.nonempty h.compact hx ht
  have hcomp := HeatDomain.kernel_compose h.isOpen ht ht x x
  rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num] at hcomp
  rw [hcomp, ← HeatDomain.flat_volume d]
  simp_rw [HeatDomain.kernel_symm U (1/2) _ x]
  exact real_row_parseval b hK

/-- The heat action on each basis vector gives its row coefficient a.e.
Countability lets us fix a single exceptional set before using Parseval.
Outside the domain both the kernel and every extended mode vanish. -/
private theorem dirichlet_diagonal (h : HeatDomain.RegularData U)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 ((dV).restrict U))) (eig : ℕ → ℝ)
    (hp : ∀ i, dirichletHeatSemigroup (𝓡 d) h.rank h.opens h.nonempty h.compact
      (1/2) (b i) = Real.exp (-eig i * (1/2)) • b i) :
    ∀ᵐ x, HasSum (fun i => Real.exp (-eig i) *
      ‖U.indicator (fun y => (b i y : ℂ)) x‖ ^ 2) (HeatDomain.kernel U 1 x x) := by
  have ht : (0 : ℝ) < 1/2 := by norm_num
  have hc (i : ℕ) : ∀ᵐ x ∂((dV).restrict U),
      (∫ y in U, HeatDomain.kernel U (1/2) x y * b i y ∂dV) =
        Real.exp (-eig i * (1/2)) * b i x := by
    have ha := dirichletHeatSemigroup_ae_eq_integral_domainHeatKernel
      (𝓡 d) h.rank h.opens h.nonempty h.compact ht (b i)
    rw [hp i] at ha
    simp_rw [HeatDomain.kernel_eq_domain h]
    exact ha.symm.trans (Lp.coeFn_smul _ _)
  rw [← HeatDomain.flat_volume d]
  filter_upwards [(ae_restrict_iff' h.isOpen.measurableSet).mp (ae_all_iff.mpr hc)] with x hx
  by_cases hxu : x ∈ U
  · refine (half_time_row h b hxu).congr_fun fun i => ?_
    rw [Set.indicator_of_mem hxu, Complex.norm_real, hx hxu i, norm_mul, mul_pow,
      Real.norm_of_nonneg (Real.exp_pos _).le, sq (Real.exp _), ← Real.exp_add,
      show -eig i * (1/2) + -eig i * (1/2) = -eig i by ring]
  · rw [HeatDomain.kernel_supported (fun hxy => hxu hxy.1)]
    simp only [Set.indicator_of_notMem hxu, norm_zero, sq, mul_zero]
    exact hasSum_zero

/-- The Dirichlet modes used for the slab overlap estimate. The dimension
and domain hypotheses give a weak spectral basis. Identification compares
its eigenvalues with the variational definition, including multiplicities.
The smooth core of the same form supplies the translation estimate. -/
theorem dirichlet_modes {d : ℕ} (hd : 2 ≤ d) {U : Set (Space d)} (hU : Domain U) :
    Nonempty (DirichletModes U) := by
  have h : HeatDomain.RegularData U :=
    ⟨by omega, hU.isOpen, hU.bounded, hU.nonempty⟩
  obtain ⟨b, eig, w, hm, _, _, hj, he, hp, _⟩ := HeatDomain.bounded_spectrum h
  have hid : HeatDomain.eigenvalue U = eig :=
    funext fun i => (HeatDomain.identify h b eig w hm hj he i).2
  have hμ : (riemannianVolume (𝓡 d) (Space d)).restrict U = volume.restrict U := by
    rw [HeatDomain.flat_volume]
  have hmeas := hU.isOpen.measurableSet
  have hext (i : ℕ) := dirichlet_extension hmeas hμ (b i)
  refine ⟨{
    u := fun i => U.indicator (fun x => (b i x : ℂ))
    mem := fun i => (hext i).1
    support := fun i => ae_of_all _ fun _ hx => Set.indicator_of_notMem hx _
    norm := fun i => (hext i).2.trans (b.orthonormal.1 i)
    diagonal := ?_
    translation := ?_
  }⟩
  · rw [hid]
    exact dirichlet_diagonal h b eig (hp (by norm_num : (0 : ℝ) ≤ 1/2))
  · intro i z
    rw [hid]
    refine translation_of_dirichlet_mode hmeas hμ
      (DomainH10.toLpRestrict (𝓡 d) h.opens) DomainH10.dirichletForm
      (HeatDomain.embedTests_dense h) ?_ (w i) (hj i) (b.orthonormal.1 i)
      (he i) .rfl z
    intro a
    refine ⟨a.val, a.property.1, a.property.2.1, a.property.2.2, ?_,
      HeatDomain.energy_embed h a⟩
    exact (DomainH10.toLpRestrict_ofSmoothCompact_ae_eq (HeatDomain.testsEquiv h a)).trans
      (EventuallyEq.of_eq (HeatDomain.asSmooth_coe h a))

end Gap
