-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.CubePower
public import Gap.Definitions
public import PaperLib.Analysis.PDE.CubeNeumannSchrodinger.Compactness
public import TauCeti.MeasureTheory.Function.Lp.Norm
public import TauCeti.MeasureTheory.Function.Lp.Restriction

@[expose] public noncomputable section

open MeasureTheory TauCeti TauCeti.PDE
open SpectralBarron (unitOpenCube unitOpenCubeOpens coe_unitOpenCubeOpens cosineHilbertBasis)
open scoped RealInnerProductSpace ContDiff

namespace Gap

variable {d m R : ℕ}

/-- Assemble the weak coordinate derivatives into a vector-valued gradient.
Both components retain their original representatives almost everywhere. -/
private theorem admissible_cube_h1 {f : Space d → ℝ} {g : Fin d → Space d → ℝ}
    (hf : Admissible (unitOpenCube d) f g) :
    ∃ v : H1Cube d, ⇑(W1p.value v) =ᵐ[volume.restrict (unitOpenCubeOpens d)] f ∧
      ⇑(W1p.gradient v) =ᵐ[volume.restrict (unitOpenCubeOpens d)]
        fun x => WithLp.toLp 2 (fun i => g i x) := by
  let G : Space d → Space d := fun x => WithLp.toLp 2 (fun i => g i x)
  have hu : MemLp f 2 (volume.restrict (unitOpenCubeOpens d : Set (Space d))) := hf.1
  have hG : MemLp G 2 (volume.restrict (unitOpenCubeOpens d : Set (Space d))) :=
    memLp_piLp_iff.mpr fun i => (hf.2 i).1
  have hloc := hf.1.locallyIntegrableOn (by norm_num)
  have hw : HasWeakFDerivOn volume (unitOpenCubeOpens d) f (fun x => innerSL ℝ (G x)) := by
    apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.hasWeakFDerivOn_of_forall hloc
    intro i
    have hi : HasWeakLineDerivOn volume (unitOpenCubeOpens d) f (g i)
        (EuclideanSpace.single i 1) := by
      refine hasWeakLineDerivOn_iff_testFunction.mpr
        ⟨inferInstance, hloc, (hf.2 i).1.locallyIntegrableOn (by norm_num), ?_⟩
      intro φ
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ,
        ← setIntegral_smul_eq_integral_smul φ]
      simp only [coe_unitOpenCubeOpens, smul_eq_mul,
        (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
      simp_rw [mul_comm _ (f _), mul_comm _ (g i _)]
      exact (hf.2 i).2 φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      G, PiLp.toLp_apply] using hi
  refine ⟨W1p.mk (mu := volume) (Omega := unitOpenCubeOpens d)
    (hu.toLp f) (hG.toLp G) ?_, ?_, ?_⟩
  · apply (hw.congr_ae hu.coeFn_toLp.symm).congr_ae_deriv
    filter_upwards [hG.coeFn_toLp] with x hx
    exact congrArg (innerSL ℝ) hx.symm
  · rw [W1p.value_mk]
    exact hu.coeFn_toLp
  · rw [W1p.gradient_mk]
    exact hG.coeFn_toLp

-- Based on the Parseval argument in the PaperLib contributors' WeylBracketing.lean
-- (Copyright (c) 2026 The PaperLib contributors, Apache 2.0). Here orthogonality
-- removes the remainder and the integer cutoff bounds each finite sum directly.
/-- Parseval and the cosine gradient bound exclude low energy when all
modes in the closed lattice ball vanish. -/
private theorem cube_cosine_energy (v : H1Cube d)
    (hz : ∀ k ∈ cubeNonneg d R, ⟪cosineHilbertBasis d k, (W1p.value v : L2Cube d)⟫ = 0) :
    Real.pi ^ 2 * ((R : ℝ) ^ 2 + 1) * ‖W1p.value v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 := by
  let u : L2Cube d := W1p.value v
  let B := cosineHilbertBasis d
  let c := Real.pi ^ 2 * ((R : ℝ) ^ 2 + 1)
  have hs := (B.hasSum_norm_inner_sq u).mul_left c
  refine le_of_tendsto hs (Filter.Eventually.of_forall fun F => ?_)
  refine le_trans (Finset.sum_le_sum fun k _ => ?_)
    (sum_freq_sq_mul_inner_cosineHilbertBasis_sq_le v F)
  change c * ‖⟪B k, u⟫‖ ^ 2 ≤ (Real.pi ^ 2 * ∑ i, (k i : ℝ) ^ 2) * ⟪u, B k⟫ ^ 2
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm (B k)]
  by_cases hk : k ∈ cubeNonneg d R
  · have hzero : ⟪B k, u⟫ = 0 := hz k hk
    simp [hzero]
  · have hlt := Nat.lt_of_not_ge (mt mem_cubeNonneg.mpr hk)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hlt) (sq_nonneg _)

/-- Evaluate a finite linear combination in L² using chosen representatives. -/
private theorem norm_sq_sum_ae {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure (Space d)} {v : Fin m → Lp E 2 μ} {f : Fin m → Space d → E}
    (hf : ∀ j, ⇑(v j) =ᵐ[μ] f j) (a : Fin m → ℝ) :
    ‖∑ j, a j • v j‖ ^ 2 = ∫ x, ‖∑ j, a j • f j x‖ ^ 2 ∂μ := by
  apply Lp.norm_sq_eq_integral_of_ae_eq
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr hf, ae_all_iff.mpr (fun j => Lp.coeFn_smul (a j) (v j))]
    with x hx hs
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (hs j).trans (congrArg (a j • ·) (hx j))

/-- The value and gradient projections of the Sobolev trial map realize
the two integrals in the Rayleigh bound. -/
private theorem trial_cube_h1 {e : ℝ} (h : Trial (unitOpenCube d) m e) :
    ∃ T : (Fin m → ℝ) →ₗ[ℝ] H1Cube d, ∀ a, a ≠ 0 →
      0 < ‖W1p.value (T a)‖ ^ 2 ∧ ‖W1p.gradient (T a)‖ ^ 2 ≤ e * ‖W1p.value (T a)‖ ^ 2 := by
  obtain ⟨u, g, hadm, htrial⟩ := h
  choose v hv hg using fun j => admissible_cube_h1 (hadm j)
  refine ⟨Fintype.linearCombination ℝ v, ?_⟩
  intro a ha
  have hval := norm_sq_sum_ae hv a
  have hgrad := norm_sq_sum_ae hg a
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hval
  simp only [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul] at hgrad
  simp only [Fintype.linearCombination_apply, map_sum, map_smul]
  rw [hval, hgrad]
  exact htrial a ha

/-- Below the next squared frequency, the low cosine coefficients determine
every member of the trial space on the open unit cube. -/
theorem cube_neu_bound {d : ℕ} (hd : 2 ≤ d) {R m : ℕ} {e : ℝ}
    (h : Trial {x : Space d | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} m e)
    (he : e < Real.pi ^ 2 * ((R : ℝ) ^ 2 + 1)) : m ≤ (cubeNonneg d R).card := by
  -- Retain the dimension hypothesis of the cube comparison, though Parseval works for all d.
  have _ := hd
  obtain ⟨T, hT⟩ := trial_cube_h1 h
  let V : (Fin m → ℝ) →ₗ[ℝ] L2Cube d := W1p.value.toLinearMap.comp T
  let C : (Fin m → ℝ) →ₗ[ℝ] (↥(cubeNonneg d R) → ℝ) :=
    LinearMap.pi fun k => (innerSL ℝ (cosineHilbertBasis d k.val)).toLinearMap.comp V
  have hinj : Function.Injective C := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra hne
    obtain ⟨hmass, henergy⟩ := hT a hne
    have hlow := cube_cosine_energy (R := R) (T a) (fun k hk => congrFun ha ⟨k, hk⟩)
    exact (mul_lt_mul_of_pos_right he hmass).not_ge (hlow.trans henergy)
  simpa only [Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hinj

end Gap
