-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.GraphBase

/-!
# Real positive subspaces of the graph space

Graph admissibility supplies the weak derivatives of the trial functions.
Positivity supplies both their independence modulo null sets and a strict
energy inequality. Compactness in the real coefficient space makes the
cutoff uniform, as required for the open Neumann count in §2.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter

namespace Gap
namespace Graph

variable {d m : ℕ} {U : Set (Space d)}

open NormedSpace (norm_normalize norm_smul_normalize) in
/-- Maximize the quotient on the unit sphere of coefficients. The empty sphere
case covers the zero-dimensional trial space. -/
private theorem strictQuotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : (Fin m → ℝ) →ₗ[ℝ] E) (G : Fin d → (Fin m → ℝ) →ₗ[ℝ] E)
    (h : ∀ a, a ≠ 0 → ∑ i, ‖G i a‖ ^ 2 < ‖V a‖ ^ 2) :
    ∃ e : ℝ, 0 ≤ e ∧ e < 1 ∧ ∀ a, a ≠ 0 →
      0 < ‖V a‖ ^ 2 ∧ ∑ i, ‖G i a‖ ^ 2 ≤ e * ‖V a‖ ^ 2 := by
  let K := Metric.sphere (0 : Fin m → ℝ) 1
  let D := fun a => ∑ i, ‖G i a‖ ^ 2
  let M := fun a => ‖V a‖ ^ 2
  have hD (a) : 0 ≤ D a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hM (a) (ha : a ≠ 0) : 0 < M a := (hD a).trans_lt (h a ha)
  have hne (a) (ha : a ∈ K) : a ≠ 0 := by
    rintro rfl
    simp [K] at ha
  have hnorm (a) (ha : a ≠ 0) : NormedSpace.normalize a ∈ K := by
    rw [Metric.mem_sphere, dist_zero_right, norm_normalize ha]
  by_cases hK : K.Nonempty
  · have cD : Continuous D :=
      continuous_finsetSum _ fun i _ => (G i).continuous_of_finiteDimensional.norm.pow 2
    have cM : Continuous M := V.continuous_of_finiteDimensional.norm.pow 2
    have cq : ContinuousOn (fun a => D a / M a) K :=
      cD.continuousOn.div cM.continuousOn fun a ha => (hM a (hne a ha)).ne'
    obtain ⟨b, hb, hbmax⟩ := (isCompact_sphere _ _).exists_isMaxOn hK cq
    have hb0 := hM b (hne b hb)
    refine ⟨D b / M b, div_nonneg (hD b) hb0.le, (div_lt_one hb0).2 (h b (hne b hb)), ?_⟩
    intro a ha
    refine ⟨hM a ha, ?_⟩
    have hu := hnorm a ha
    have hunit : D (NormedSpace.normalize a) ≤ D b / M b * M (NormedSpace.normalize a) :=
      (div_le_iff₀ (hM _ (hne _ hu))).mp (hbmax hu)
    -- Both energies scale by the same square when we undo normalization.
    have hscale (r : ℝ) (u : Fin m → ℝ) {q : ℝ} (hu : D u ≤ q * M u) :
        D (r • u) ≤ q * M (r • u) := by
      simp only [D, M, map_smul, norm_smul, mul_pow, ← Finset.mul_sum]
      rw [mul_left_comm q]
      exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    simpa only [norm_smul_normalize] using hscale ‖a‖ _ hunit
  · exact ⟨0, le_rfl, zero_lt_one, fun a ha => (hK ⟨_, hnorm a ha⟩).elim⟩

/-- Project to real L² after forming the graph vector with coefficients `a`. -/
private def realCoord {Y : Submodule ℝ (H U)} (b : Module.Basis (Fin m) ℝ Y)
    (T : H U →ₗ[ℝ] Mode U) :
    (Fin m → ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) :=
  (Complex.reCLM.compLpₗ 2 (volume.restrict U)).comp
    (T.comp (Y.subtype.comp b.equivFun.symm.toLinearMap))

/-- The L² norm of a real function can be computed with any representative. -/
private theorem integral_sq_eq {f : Space d → ℝ} {v : Lp ℝ 2 (volume.restrict U)}
    (hv : ⇑v =ᵐ[volume.restrict U] f) :
    (∫ p in U, f p ^ 2) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with p hp
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hp]

/-- Each diagonal term of `realForm` is a squared norm of a linear map
on the coefficient space. This gives continuity in the coefficients. -/
private theorem realCoord_norm_sq {Y : Submodule ℝ (H U)} (b : Module.Basis (Fin m) ℝ Y)
    (T : H U →ₗ[ℝ] Mode U) (a : Fin m → ℝ) :
    (∫ p in U, (T (b.equivFun.symm a) p).re * (T (b.equivFun.symm a) p).re) =
      ‖realCoord b T a‖ ^ 2 := by
  simp only [← sq]
  exact integral_sq_eq (Complex.reCLM.coeFn_compLp (T (b.equivFun.symm a)))

/-- L² addition and scalar multiplication agree with pointwise operations
only almost everywhere. This is the representative used in `Trial`. -/
private theorem realCoord_ae {Y : Submodule ℝ (H U)} (b : Module.Basis (Fin m) ℝ Y)
    (T : H U →ₗ[ℝ] Mode U) (a : Fin m → ℝ) :
    ⇑(realCoord b T a) =ᵐ[volume.restrict U] fun p => ∑ j, a j * (T (b j) p).re := by
  let R := Complex.reCLM.compLpₗ 2 (volume.restrict U)
  change ⇑(R (T (Y.subtype (b.equivFun.symm a)))) =ᵐ[volume.restrict U] _
  simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul]
  have hterm (j : Fin m) : ⇑(a j • R (T (Y.subtype (b j)))) =ᵐ[volume.restrict U]
      fun p => a j * (T (b j) p).re := by
    filter_upwards [Lp.coeFn_smul (a j) (R (T (Y.subtype (b j)))),
      Complex.reCLM.coeFn_compLp (T (b j))] with p hs hr
    rw [hs, Pi.smul_apply, smul_eq_mul]
    exact congrArg (a j * ·) hr
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr hterm] with p hp
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => hp j

/-- A strictly positive real subspace supplies a trial space at one common
cutoff below one. The only weak derivative input is `hadm`, applied to each
basis vector. Positivity is tested on the entire subspace. -/
theorem exists_trial_of_realForm_pos
    (hadm : ∀ z : H U, Admissible U (fun p => (J U z p).re)
      (fun i p => (grad z.val i p).re))
    (Y : Submodule ℝ (H U)) [FiniteDimensional ℝ Y]
    (hy : ∀ y ∈ Y, y ≠ 0 → 0 < realForm y y) :
    ∃ e : ℝ, 0 ≤ e ∧ e < 1 ∧ Trial U (Module.finrank ℝ Y) e := by
  let b := Module.finBasis ℝ Y
  let V : H U →ₗ[ℝ] Mode U := ((J U).restrictScalars ℝ).toLinearMap
  let G (i : Fin d) : H U →ₗ[ℝ] Mode U :=
    { toFun := fun z => grad z.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hpos (a : Fin (Module.finrank ℝ Y) → ℝ) (ha : a ≠ 0) :
      ∑ i, ‖realCoord b (G i) a‖ ^ 2 < ‖realCoord b V a‖ ^ 2 := by
    have hne : (b.equivFun.symm a : H U) ≠ 0 := by
      intro hzero
      apply ha
      apply b.equivFun.symm.injective
      rw [map_zero]
      exact Subtype.ext hzero
    simp_rw [← realCoord_norm_sq]
    exact sub_pos.mp (hy _ (b.equivFun.symm a).property hne)
  obtain ⟨e, he, he1, hbound⟩ :=
    strictQuotient (realCoord b V) (fun i => realCoord b (G i)) hpos
  refine ⟨e, he, he1, (fun j p => (V (b j) p).re), (fun j i p => (G i (b j) p).re),
    (fun j => hadm (b j)), ?_⟩
  intro a ha
  have hmass := integral_sq_eq (realCoord_ae b V a)
  have hgrad :
      (∫ p in U, ∑ i, (∑ j, a j * (G i (b j) p).re) ^ 2) =
        ∑ i, ‖realCoord b (G i) a‖ ^ 2 := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => integral_sq_eq (realCoord_ae b (G i) a)
    · intro i _
      exact ((Lp.memLp _).ae_eq (realCoord_ae b (G i) a)).integrable_sq
  dsimp only
  rw [hmass, hgrad]
  exact hbound a ha

/-- The open Neumann count bounds the strict positive index of the real
graph form. Once `hadm` is supplied, the argument works on any set. -/
theorem real_index_le {n : ℕ} (hn : Upper U 1 n)
    (hadm : ∀ z : H U, Admissible U (fun p => (J U z p).re)
      (fun i p => (grad z.val i p).re))
    (Y : Submodule ℝ (H U)) [FiniteDimensional ℝ Y]
    (hy : ∀ y ∈ Y, y ≠ 0 → 0 < realForm y y) :
    Module.finrank ℝ Y ≤ n := by
  obtain ⟨e, he, he1, ht⟩ := exists_trial_of_realForm_pos hadm Y hy
  exact hn _ e he he1 ht

end Graph
end Gap
