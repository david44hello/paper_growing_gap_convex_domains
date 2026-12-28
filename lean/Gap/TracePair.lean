-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.WallOperator
public import Gap.PairTrace
public import Gap.FourierWeight
public import Gap.BoundaryReduction

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {U : Set (Space d)} {W : Boundary d} {σ : Measure (Space d)}

theorem kernel_hermitian (U : Set (Space d)) (p q : Space d) :
    kernel U q p = star (kernel U p q) := by
  open scoped ComplexConjugate in
    change kernel U q p = conj (kernel U p q)
  unfold kernel indicatorTransform
  rw [real_inner_comm q p, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← neg_sub q p,
    inner_neg_left, Complex.ofReal_neg, neg_mul, mul_neg]

def pairValue (U : Set (Space d)) (N : Space d → Space d) (σ : Measure (Space d)) : ℝ :=
  ∫ x, ∫ z, pairingKernel (surface d) radial window₀.b (N x) z *
    U.indicator (fun _ => (1:ℝ)) (x-z) ∂volume ∂σ

theorem radial_weight (d : ℕ) :
    ∃ g : Space d → ℂ, Integrable g ∧
      ∀ h : Space d, (radial ‖h‖ : ℂ) =
        ∫ ξ, g ξ * Complex.exp ((⟪h,ξ⟫:ℂ)*Complex.I) := by
  refine exists_radial_fourier_weight (v := radial) (r := 1) (R := Real.sqrt 3)
    (annularBump.contDiff.comp (contDiff_id.pow 2)) one_pos ?_ ?_
  · intro t ht hlt
    by_contra hn
    exact hlt.not_ge (radial_support ht hn).1
  · intro t hgt
    by_contra hn
    exact hgt.not_ge (radial_support ((Real.sqrt_nonneg _).trans hgt.le) hn).2

/-- With the cut-wall map in hand, a single integrable multiplier works for
all the sets and pieces of the given dimension. -/
theorem test_constant (d : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ U : Set (Space d), Domain U → ∀ W : Boundary d,
      ∀ σ : Measure (Space d), ∀ [IsFiniteMeasure σ], ∀ A : SphereOp d, ∀ M : ℝ, ‖A‖ ≤ M →
      Acts A σ W.N window₀.b → ∀ R : Resolution U (surface d),
      Nonempty (PairTest R (L*M) (pairValue U W.N σ)) := by
  obtain ⟨g,hg,hw⟩ := radial_weight d
  have hpos : 0 ≤ ∫ ξ, ‖g ξ‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨1 + ∫ ξ, ‖g ξ‖, by positivity, ?_⟩
  intro U hU W σ hσ A M hM hA R
  refine ⟨⟨A, phase (surface d),g,hg,fun i => phase_orbit _, ?_, ?_⟩⟩
  · exact mul_le_mul (by linarith) hM (norm_nonneg _) (by positivity)
  let B := fun p q : Space d => (radial ‖q-p‖ : ℂ) * cutWall σ W.N window₀.b p q
  have hX : Continuous (indicatorTransform U) := continuous_X hU.bounded
  have hK : Continuous (fun t : Space d × Space d => kernel U t.1 t.2) := by
    unfold kernel
    fun_prop
  have hb := window₀.smooth.continuous
  have hwall := continuous_cutWall (σ := σ) W.normal W.unit hb
  have hB : Continuous (fun t : Space d × Space d => B t.1 t.2) :=
    (radial_cont.comp (continuous_snd.sub continuous_fst).norm).ofReal.mul hwall
  have hid := hilbertSchmidt_pairing_of_sphere_operator (kernel U) B R.basis R.ev
    R.T hK hB (surface_norm d) (kernel_hermitian U) R.action R.eigen
  have hw' (i : ℕ) :
      (∫ p, ∫ q, star (R.basis i p) * B p q * R.basis i q ∂surface d ∂surface d) =
        ∫ ξ, g ξ * inner ℂ (phase (surface d) ξ (R.basis i))
          (A (phase (surface d) ξ (R.basis i))) :=
    fourier_weight_diagonal (w := fun z => (radial ‖z‖ : ℂ))
      (surface_norm d) hwall.continuousOn hA hg hw (R.basis i)
  simp_rw [hw'] at hid
  rw [hid]
  exact (wall_volume_pairing (σ := σ) hU.isOpen hU.bounded W.normal
    (ae_of_all _ W.unit) radial_cont hb).symm

end Gap
