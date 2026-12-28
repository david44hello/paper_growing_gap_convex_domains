-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.CubePower
public import Gap.Definitions
public import PaperLib.Analysis.PDE.BoxSineBasis
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.W1p.Zero

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace TauCeti TauCeti.PDE
open scoped Distributions Gradient InnerProductSpace

namespace Gap

variable {d : ℕ} {Ω : Opens (Space d)}

/- The two test-function integral comparisons adapt the argument in
PaperLib.Analysis.Spectral.DirichletMaxMin.WeylBracketing
(Copyright (c) 2026 The PaperLib contributors, Apache 2.0). -/
private theorem test_value_norm_sq (φ : 𝓓(Ω, ℝ)) :
    ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 = HeatDomain.mass φ := by
  rw [← W1p.integral_value_sq_eq_norm_value_sq, HeatDomain.mass]
  calc
    _ = ∫ x in (Ω : Set (Space d)), (φ x) ^ 2 := by
      apply integral_congr_ae
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ] with x hx
      rw [hx]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)),
        zero_pow two_ne_zero]

private theorem test_gradient_norm_sq (φ : 𝓓(Ω, ℝ)) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 = HeatDomain.energy φ := by
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, W1p.gradient_ofTestFunctionₗ]
  calc
    _ = ∫ x in (Ω : Set (Space d)), ‖∇ (φ : Space d → ℝ) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      rw [hx]
    _ = ∫ x, ‖∇ (φ : Space d → ℝ) x‖ ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [gradient_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)),
          norm_zero, zero_pow two_ne_zero]
    _ = HeatDomain.energy φ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      dsimp only
      rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_sq_inner_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_gradient_left, EuclideanSpace.basisFun_apply]

/-- Approximate the first `n + 1` weak modes by smooth tests, preserving
dimension and any strict upper bound on their Rayleigh quotients. -/
private theorem eigenvalue_le_of_gradient_modes
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (Space d)))))
    (lam : ℕ → ℝ) (u : ℕ → W1p0 volume Ω 2) (hm : Monotone lam)
    (hv : ∀ i, W1p0.valueL (u i) = b i)
    (he : ∀ i (v : W1p0 volume Ω 2),
      ⟪W1p.gradient (u i).val, W1p.gradient v.val⟫_ℝ = lam i * ⟪b i, W1p0.valueL v⟫_ℝ)
    (n : ℕ) : HeatDomain.eigenvalue (Ω : Set (Space d)) n ≤ lam n := by
  let D : 𝓓(Ω, ℝ) →ₗ[ℝ] W1p0 volume Ω 2 :=
    (W1p.ofTestFunctionₗ volume Ω 2).codRestrict _ fun φ =>
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ
  have hD : DenseRange D := by
    intro v
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    change v.val ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2))
    rw [← coe_w1p0Submodule]
    exact v.property
  let G := W1p.gradient.comp (w1p0Submodule volume Ω 2).toSubmodule.subtypeL
  refine le_of_forall_gt_imp_ge_of_dense fun m hmn => ?_
  obtain ⟨W, _, hdim, hq⟩ := HeatDomain.exists_upper_subspace_of_denseRange
    (X := W1p0 volume Ω 2) (H := Lp ℝ 2 (volume.restrict (Ω : Set (Space d))))
    W1p0.valueL ((innerSL ℝ).bilinearComp G G) b lam u hm hv he D hD n hmn
  apply HeatDomain.eigenvalue_le_of_mem _ (fun _ h => HeatDomain.bound_nonneg h)
  let I := FunLike.coeLinearMap ℝ 𝓓(Ω, ℝ)
  refine ⟨W.map I, ?_, ?_, ?_⟩
  · rintro _ ⟨φ, _, rfl⟩
    exact ⟨φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset⟩
  · exact (W.equivMapOfInjective I DFunLike.coe_injective).finrank_eq.symm.trans hdim
  · rintro _ ⟨φ, hφ, rfl⟩
    have h := hq φ hφ
    change ⟪G (D φ), G (D φ)⟫_ℝ ≤ m * ‖W1p0.valueL (D φ)‖ ^ 2 at h
    rw [real_inner_self_eq_norm_sq, W1p0.valueL_apply] at h
    change HeatDomain.energy φ ≤ m * HeatDomain.mass φ
    rw [← test_gradient_norm_sq, ← test_value_norm_sq]
    exact h

/-- The Dirichlet eigenvalues of the unit cube are bounded above by the
ordered product sine eigenvalues, with each mode counted separately. -/
theorem cube_dir_modes {d : ℕ} (hd : 2 ≤ d) :
    ∃ e : ℕ ≃ (Fin d → ℕ),
      Monotone (TauCeti.PDE.openBoxDirichletEigenvalue (fun _ : Fin d => 0) (fun _ => 1) ∘ e) ∧
      ∀ n, dir {x : Space d | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} (n + 1) ≤
        TauCeti.PDE.openBoxDirichletEigenvalue (fun _ => 0) (fun _ => 1) (e n) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let a : Fin d → ℝ := fun _ => 0
  let b : Fin d → ℝ := fun _ => 1
  have hab : ∀ i, a i < b i := fun _ => zero_lt_one
  obtain ⟨e, B, hm, _, hB, _⟩ := exists_openBoxSineHilbertBasis_nat_monotone hab
  choose u hu he using fun i => exists_w1p0_openBoxSineHilbertBasis hab (e i)
  refine ⟨e, hm, fun n => ?_⟩
  have hΩ : (openBox a b : Set (Space d)) = {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} :=
    coe_openBox a b
  rw [dir, Nat.add_sub_cancel, ← hΩ]
  refine eigenvalue_le_of_gradient_modes B _ u hm ?_ ?_ n
  · intro i
    rw [W1p0.valueL_apply, hu i, hB i]
  · intro i v
    rw [← energyFormH1_one_zero_zero_eq_inner, he i v, hu i, hB i, W1p0.valueL_apply]
    rfl

end Gap
