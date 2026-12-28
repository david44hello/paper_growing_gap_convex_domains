-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Definitions

/-!
# The sharp slab bound for the first Dirichlet eigenvalue

We apply the one-dimensional ground state identity along the slab normal.
Mathlib's integration by parts for directional derivatives carries out the
slicing. The multiplier is singular at the walls. Its product with the
squared test function vanishes near both walls and is smooth everywhere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace Gap
variable {d : ℕ} {U : Set (Space d)} {w : ℝ}

namespace Slab

/-- An open set in the closed slab misses both walls. -/
private theorem strict {v : Space d} (hv : ‖v‖ = 1) {a : ℝ} (ho : IsOpen U)
    (hs : ∀ y ∈ U, a ≤ ⟪v,y⟫ ∧ ⟪v,y⟫ ≤ a + w) {x : Space d} (hx : x ∈ U) :
    ⟪v,x⟫ ∈ Ioo a (a + w) := by
  have surj : Function.Surjective (innerSL ℝ v) := by
    intro t
    refine ⟨t • v, ?_⟩
    simp [innerSL_apply_apply, hv]
  have sub : innerSL ℝ v '' U ⊆ Icc a (a + w) := by
    rintro _ ⟨y,hy,rfl⟩
    exact hs y hy
  rw [← interior_Icc]
  exact interior_maximal sub ((innerSL ℝ v).isOpenMap surj U ho) ⟨x,hx,rfl⟩

/-- Cauchy-Schwarz in the coordinate system used by HeatDomain.energy. -/
private theorem normal_le (L : Space d →L[ℝ] ℝ) {v : Space d} (hv : ‖v‖ = 1) :
    (L v)^2 ≤ ∑ i : Fin d, (L (EuclideanSpace.single i 1))^2 := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v)
  simp only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] at h
  rw [← h]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => v i)
    (fun i => L (EuclideanSpace.single i 1))
  rwa [← EuclideanSpace.real_norm_sq_eq, hv, one_pow, one_mul] at cs

private theorem square_integrable {u : Space d → ℝ} (hc : Continuous u)
    (hs : HasCompactSupport u) : Integrable (fun x => u x ^ 2) := by
  apply (hc.pow 2).integrable_of_hasCompactSupport
  simp_rw [sq]
  exact hs.mul_right (f' := u)

private theorem deriv_continuous {u : Space d → ℝ} (hu : ContDiff ℝ ∞ u) (v : Space d) :
    Continuous (fun x => fderiv ℝ u x v) :=
  (hu.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The directional derivative of a smooth compactly supported scalar integrates to zero.
Use the constant function as the other factor in integration by parts. -/
private theorem integral_deriv {F : Space d → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : HasCompactSupport F) (v : Space d) :
    (∫ x, fderiv ℝ F x v) = 0 := by
  have h1 := hF.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have h2 := (deriv_continuous hF v).integrable_of_hasCompactSupport
    (μ := volume) (hs.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Space d => (1 : ℝ)) (g := F) (v := v)
    (by simp) (by simpa using h2) (by simpa using h1)
    (fun _ _ => differentiableAt_const _) (fun x _ => hF.differentiable (by simp) x)
  simpa using h

/-- Completing the square along a unit direction. Only the behavior of the
multiplier on the topological support is needed. There the identity is
`(Dᵥu)² + Dᵥ(u²g) - k²u² = (Dᵥu + ug)²`. -/
private theorem ground_state {v : Space d} (hv : ‖v‖ = 1) {u : Space d → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (k : ℝ) (g : Space d → ℝ)
    (hg : ∀ x ∈ tsupport u, ContDiffAt ℝ ∞ g x ∧
      fderiv ℝ g x v = k^2 + (g x)^2) :
    k^2 * HeatDomain.mass u ≤ HeatDomain.energy u := by
  let F := (u * u) * g
  have hsub : tsupport F ⊆ tsupport u :=
    (tsupport_mul_subset_left (f := u * u) (g := g)).trans
      (tsupport_mul_subset_left (f := u) (g := u))
  have hFc : HasCompactSupport F := (hs.mul_right (f' := u)).mul_right
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport u
    · exact (hu.contDiffAt.mul hu.contDiffAt).mul (hg x hx).1
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (mt (@hsub x) hx)
      exact contDiffAt_const.congr_of_eventuallyEq hz
  let E := fun x => ∑ i : Fin d, (fderiv ℝ u x (EuclideanSpace.single i 1))^2
  have hE : Integrable E := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact square_integrable (deriv_continuous hu _) (hs.fderiv_apply ℝ _)
  have hD : Integrable (fun x => fderiv ℝ F x v) :=
    (deriv_continuous hF v).integrable_of_hasCompactSupport (hFc.fderiv_apply ℝ v)
  have hpoint (x : Space d) : k^2 * u x ^ 2 ≤ E x + fderiv ℝ F x v := by
    refine le_trans ?_ (add_le_add_left (normal_le (fderiv ℝ u x) hv) _)
    by_cases hx : x ∈ tsupport u
    · obtain ⟨hgc,hd⟩ := hg x hx
      have du := (hu.differentiable (by simp) x).hasFDerivAt
      have dg := (hgc.differentiableAt (by simp)).hasFDerivAt
      unfold F
      rw [((du.mul du).mul dg).fderiv]
      change k^2 * u x ^ 2 ≤ (fderiv ℝ u x v)^2 +
        (u x * u x * fderiv ℝ g x v +
          g x * (u x * fderiv ℝ u x v + u x * fderiv ℝ u x v))
      rw [hd]
      nlinarith only [sq_nonneg (fderiv ℝ u x v + u x * g x)]
    · have hz : u x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      rw [fderiv_of_notMem_tsupport ℝ (mt (@hsub x) hx), hz]
      simpa using sq_nonneg (fderiv ℝ u x v)
  have h := integral_mono ((square_integrable hu.continuous hs).const_mul (k^2))
    (hE.add hD) hpoint
  rw [integral_const_mul, integral_add' hE hD, integral_deriv hF hFc, add_zero] at h
  exact h

/-- The sharp interval inequality for every test function in an open slab.
The multiplier is minus the logarithmic derivative of the positive sine
profile with zeros at the two walls. -/
theorem test_energy (ho : IsOpen U) (hw : 0 < w) (hs : Slab U w)
    {u : Space d → ℝ} (hu : u ∈ HeatDomain.testFunctions U) :
    (Real.pi / w)^2 * HeatDomain.mass u ≤ HeatDomain.energy u := by
  obtain ⟨v,hv,a,ha⟩ := hs
  let k := Real.pi / w
  let θ := fun x : Space d => k * (⟪v,x⟫ - a) - Real.pi / 2
  refine ground_state hv hu.1 hu.2.1 k (fun x => k * Real.tan (θ x)) ?_
  intro x hx
  obtain ⟨hlo,hhi⟩ := strict hv ho ha (hu.2.2 hx)
  have hk : 0 < k := div_pos Real.pi_pos hw
  have hθ : Real.cos (θ x) ≠ 0 := by
    have hkw : k * w = Real.pi := div_mul_cancel₀ _ hw.ne'
    have hl := mul_pos hk (sub_pos.mpr hlo)
    have hr := mul_lt_mul_of_pos_left (show ⟪v,x⟫ - a < w by linarith) hk
    apply (Real.cos_pos_of_mem_Ioo _).ne'
    unfold θ
    constructor <;> linarith
  have hc : ContDiff ℝ ∞ θ := by
    change ContDiff ℝ ∞ (fun y => k * (innerSL ℝ v y - a) - Real.pi / 2)
    fun_prop
  have hd : HasFDerivAt θ (k • innerSL ℝ v) x :=
    ((((innerSL ℝ v).hasFDerivAt).sub_const a).const_mul k).sub_const _
  constructor
  · exact contDiffAt_const.mul ((Real.contDiffAt_tan.mpr hθ).comp x hc.contDiffAt)
  · have ht := ((Real.hasDerivAt_tan hθ).comp_hasFDerivAt x hd).const_mul k
    change fderiv ℝ (fun y => k * (Real.tan ∘ θ) y) x v = _
    rw [ht.fderiv]
    change k * (1 / Real.cos (θ x)^2 * (k * ⟪v,v⟫)) = _
    rw [real_inner_self_eq_norm_sq, hv, one_div, ← Real.inv_one_add_tan_sq hθ, inv_inv]
    ring

/-- A continuous, nonzero test has positive mass, since volume has full support. -/
private theorem test_mass_pos {u : Space d → ℝ} (hu : u ∈ HeatDomain.testFunctions U)
    (hne : u ≠ 0) : 0 < HeatDomain.mass u := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  exact integral_pos_of_integrable_nonneg_ne_zero (x := x) (hu.1.continuous.pow 2)
    (square_integrable hu.1.continuous hu.2.1) (fun _ => sq_nonneg _) (pow_ne_zero _ hx)

/-- One smooth bump suffices to show the set in the first variational
infimum is nonempty. We do not need the existence of higher test spaces. -/
private theorem first_bounds_nonempty (ho : IsOpen U) (hne : U.Nonempty) :
    (HeatDomain.dirichletUpperBounds U 0).Nonempty := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let u : Space d → ℝ := b
  have hu : u ∈ HeatDomain.testFunctions U := by
    refine ⟨b.contDiff, b.hasCompactSupport, ?_⟩
    rw [show tsupport u = _ from b.tsupport_eq]
    exact hsub
  have hu0 : u ≠ 0 := by
    have hpos : 0 < u x := b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)
    exact fun e => hpos.ne' (congrFun e x)
  have hp := test_mass_pos hu hu0
  refine ⟨HeatDomain.energy u / HeatDomain.mass u, Submodule.span ℝ {u},
    (Submodule.span_singleton_le_iff_mem _ _).mpr hu, finrank_span_singleton hu0, ?_⟩
  intro f hf
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hf
  have hm : HeatDomain.mass (c • u) = c^2 * HeatDomain.mass u := by
    simp only [HeatDomain.mass, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  have he : HeatDomain.energy (c • u) = c^2 * HeatDomain.energy u := by
    unfold HeatDomain.energy
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [fderiv_const_smul_field, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (c * fderiv ℝ u y (EuclideanSpace.single i 1)) ^ 2 = _
    exact mul_pow _ _ _
  rw [hm, he, mul_left_comm (_ / _) (c^2), div_mul_cancel₀ _ hp.ne']

/-- Sharp first Dirichlet bound. Only openness and nonemptiness are needed
in addition to the positive slab width and containment. -/
theorem interval (ho : IsOpen U) (hne : U.Nonempty) (hw : 0 < w) (hs : Slab U w) :
    Real.pi^2 ≤ w^2 * dir U 1 := by
  rw [← div_le_iff₀' (sq_pos_of_pos hw), ← div_pow]
  apply le_csInf (first_bounds_nonempty ho hne)
  rintro m ⟨V,hV,hn,hq⟩
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u,hu⟩ := exists_ne (0 : V)
  have ht := hV u.property
  have hp := test_mass_pos ht (fun e => hu (Subtype.ext e))
  exact le_of_mul_le_mul_right ((test_energy ho hw hs ht).trans (hq u.val u.property)) hp

end Slab

/-- The interval field of ConvexGeometry for the dimensions of the main theorem.
The proof above is dimension independent. -/
theorem interval (_hd : 2 ≤ d) {U : Set (Space d)} {w : ℝ}
    (hU : Domain U) (hw : 0 < w) (hs : Slab U w) :
    Real.pi^2 ≤ w^2 * dir U 1 :=
  Slab.interval hU.isOpen hU.nonempty hw hs

end Gap
end
end
