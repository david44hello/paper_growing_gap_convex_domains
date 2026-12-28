-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.GraphBase

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

namespace Graph

variable {d : ℕ} {U : Set (Space d)}

def B (U : Set (Space d)) : H U →ₗ⋆[ℂ] H U →ₗ[ℂ] ℂ :=
  (2 : ℂ) • (((innerₛₗ ℂ (E := Mode U)).comp (J U).toLinearMap).compl₂ (J U).toLinearMap) -
    (innerₛₗ ℂ (E := H U))

theorem B_apply (x y : H U) : B U x y = energy x y := rfl

theorem hermitian (U : Set (Space d)) : (B U).IsSymm := by
  constructor
  intro x y
  rw [B_apply, B_apply]
  unfold energy
  simp only [map_sub, map_mul, map_ofNat, inner_conj_symm]

def component (U : Set (Space d)) (i : Fin d) : H U →ₗ[ℂ] Mode U where
  toFun x := grad x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rePair (U : Set (Space d)) : Mode U →ₗ[ℝ] Mode U →ₗ[ℝ] ℝ :=
  let R := (Complex.reCLM.compLpL 2 (volume.restrict U)).toLinearMap
  (innerₗ _).compl₁₂ R R

theorem rePair_apply (x y : Mode U) :
    rePair U x y = ∫ p in U, (x p).re * (y p).re := by
  change inner ℝ (Complex.reCLM.compLpL 2 (volume.restrict U) x)
    (Complex.reCLM.compLpL 2 (volume.restrict U) y) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Complex.reCLM.coeFn_compLpL x,Complex.reCLM.coeFn_compLpL y] with p hp hq
  rw [hp,hq,Real.inner_apply]
  rfl

def realB (U : Set (Space d)) : H U →ₗ[ℝ] H U →ₗ[ℝ] ℝ :=
  let j := (J U).toLinearMap.restrictScalars ℝ
  let g := fun i => (component U i).restrictScalars ℝ
  (rePair U).compl₁₂ j j - ∑ i, (rePair U).compl₁₂ (g i) (g i)

theorem realB_apply (x y : H U) : realB U x y = realForm x y := by
  simp only [realB, realForm, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.restrictScalars_apply, rePair_apply]
  rfl

theorem realB_comm (x y : H U) : realB U x y = realB U y x := by
  rw [realB_apply, realB_apply]
  unfold realForm
  congr 1
  · exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)
  · exact Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)

theorem rePair_sq (z : Mode U) :
    rePair U z z + rePair U (Complex.I • z) (Complex.I • z) = ‖z‖^2 := by
  have hi (f : Mode U) : Integrable (fun p => (f p).re * (f p).re) (volume.restrict U) := by
    have h := (Lp.memLp (Complex.reCLM.compLpL 2 (volume.restrict U) f)).integrable_sq
    apply h.congr
    filter_upwards [Complex.reCLM.coeFn_compLpL f] with p hp
    rw [hp, sq]
    rfl
  rw [rePair_apply, rePair_apply, ← integral_add (hi z) (hi _),
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul Complex.I z] with p hp
  simp [hp,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

theorem energy_diag (x : H U) : (energy x x).re =
    ‖J U x‖^2 - ∑ i, ‖grad x.val i‖^2 := by
  have h : ‖x‖^2 = ‖J U x‖^2 + ∑ i, ‖grad x.val i‖^2 := by
    change ‖x.val‖^2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    rfl
  unfold energy
  have h₁ : (inner ℂ (J U x) (J U x)).re = ‖J U x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (J U x)
  have h₂ : (inner ℂ x x).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [Complex.sub_re, Complex.mul_re, h₁, h₂, h]
  norm_num
  ring

theorem energy_le_mass (x : H U) : (B U x x).re ≤ ‖J U x‖^2 := by
  rw [B_apply, energy_diag]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem realB_complex (x : H U) :
    realB U x x + realB U (Complex.I • x) (Complex.I • x) = (energy x x).re := by
  rw [energy_diag]
  simp only [realB, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, map_smul]
  rw [sub_add_sub_comm, ← Finset.sum_add_distrib, rePair_sq]
  simp only [rePair_sq]
  rfl

end Graph
end Gap
