-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section

namespace Gap

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators Pointwise
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

section SinglePatch

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [CompleteSpace Y]

/-- The quadratic form of `A A*` is the squared norm of `A* z`. -/
theorem patch_adjoint_norm_sq (A : H →L[ℂ] Y) (z : Y) :
    ‖A.adjoint z‖ ^ 2 = (⟪z, A (A.adjoint z)⟫_ℂ).re := by
  calc
    ‖A.adjoint z‖ ^ 2 = (⟪A.adjoint z, A.adjoint z⟫_ℂ).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (A.adjoint z)).symm
    _ = (⟪z, A (A.adjoint z)⟫_ℂ).re := by
      rw [A.adjoint_inner_left]

/-- A quadratic form bound for `A A*` bounds the norm of the patch map. -/
theorem patch_opNorm_le_sqrt (A : H →L[ℂ] Y) {M : ℝ}
    (hA : ∀ z : Y, (⟪z, A (A.adjoint z)⟫_ℂ).re ≤ M * ‖z‖ ^ 2) :
    ‖A‖ ≤ Real.sqrt M := by
  rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]
  refine A.adjoint.opNorm_le_bound (Real.sqrt_nonneg M) fun z => ?_
  have hz : ‖A.adjoint z‖ ^ 2 ≤ M * ‖z‖ ^ 2 :=
    (patch_adjoint_norm_sq A z).trans_le (hA z)
  calc
    ‖A.adjoint z‖ ≤ Real.sqrt (M * ‖z‖ ^ 2) :=
      Real.le_sqrt_of_sq_le hz
    _ = Real.sqrt M * ‖z‖ := by
      rw [Real.sqrt_mul' M (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg _)]

/-- The contribution of one normal patch to the cutoff operator. -/
noncomputable def patchOperator (A B : H →L[ℂ] Y) : H →L[ℂ] H :=
  (1 / (2 * Complex.I) : ℂ) • (A.adjoint.comp B - B.adjoint.comp A)

/-- The factor `1 / (2i)` cancels the factor two from the triangle inequality. -/
theorem norm_patchOperator_le_mul (A B : H →L[ℂ] Y) :
    ‖patchOperator A B‖ ≤ ‖A‖ * ‖B‖ := by
  have hcomp (S T : H →L[ℂ] Y) :
      ‖S.adjoint.comp T‖ ≤ ‖S‖ * ‖T‖ := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint S]
    exact S.adjoint.opNorm_comp_le T
  have hsub :
      ‖A.adjoint.comp B - B.adjoint.comp A‖ ≤
        ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
    (norm_sub_le _ _).trans (add_le_add (hcomp A B) (hcomp B A))
  rw [patchOperator, norm_smul, norm_div, norm_one, norm_mul,
    Complex.norm_two, Complex.norm_I, mul_one]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖A‖ * ‖B‖ + ‖B‖ * ‖A‖) :=
      mul_le_mul_of_nonneg_left hsub (by norm_num)
    _ = ‖A‖ * ‖B‖ := by ring

/-- The scalar reduction for a single patch, allowing a zero patch space. -/
theorem norm_patchOperator_le (A B : H →L[ℂ] Y) {M : ℝ}
    (hM : 0 ≤ M)
    (hA : ∀ z : Y, (⟪z, A (A.adjoint z)⟫_ℂ).re ≤ M * ‖z‖ ^ 2)
    (hB : ∀ z : Y, (⟪z, B (B.adjoint z)⟫_ℂ).re ≤ M * ‖z‖ ^ 2) :
    ‖patchOperator A B‖ ≤ M := by
  calc
    ‖patchOperator A B‖ ≤ ‖A‖ * ‖B‖ :=
      norm_patchOperator_le_mul A B
    _ ≤ Real.sqrt M * Real.sqrt M :=
      mul_le_mul (patch_opNorm_le_sqrt A hA) (patch_opNorm_le_sqrt B hB)
        (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = M := Real.mul_self_sqrt hM

/-- For a nontrivial patch space the quadratic bounds imply `0 ≤ M`. -/
theorem norm_patchOperator_le_of_nontrivial [Nontrivial Y]
    (A B : H →L[ℂ] Y) {M : ℝ}
    (hA : ∀ z : Y, (⟪z, A (A.adjoint z)⟫_ℂ).re ≤ M * ‖z‖ ^ 2)
    (hB : ∀ z : Y, (⟪z, B (B.adjoint z)⟫_ℂ).re ≤ M * ‖z‖ ^ 2) :
    ‖patchOperator A B‖ ≤ M := by
  obtain ⟨z, hz⟩ := exists_ne (0 : Y)
  have hsq : ‖A.adjoint z‖ ^ 2 ≤ M * ‖z‖ ^ 2 :=
    (patch_adjoint_norm_sq A z).trans_le (hA z)
  have hM : 0 ≤ M :=
    nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hsq)
      (pow_pos (norm_pos_iff.mpr hz) 2)
  exact norm_patchOperator_le A B hM hA hB

end SinglePatch

section FinitePatches

variable {ι : Type*} {Y : ι → Type*}
  [∀ i, NormedAddCommGroup (Y i)]
  [∀ i, InnerProductSpace ℂ (Y i)]
  [∀ i, CompleteSpace (Y i)]

/-- Sum the patch estimates, allowing different target Hilbert spaces
and different quadratic form bounds on each patch. -/
theorem norm_sum_patchOperator_le (s : Finset ι)
    (A B : ∀ i, H →L[ℂ] Y i) (M : ι → ℝ)
    (hM : ∀ i ∈ s, 0 ≤ M i)
    (hA : ∀ i ∈ s, ∀ z : Y i,
      (⟪z, A i ((A i).adjoint z)⟫_ℂ).re ≤ M i * ‖z‖ ^ 2)
    (hB : ∀ i ∈ s, ∀ z : Y i,
      (⟪z, B i ((B i).adjoint z)⟫_ℂ).re ≤ M i * ‖z‖ ^ 2) :
    ‖∑ i ∈ s, patchOperator (A i) (B i)‖ ≤ ∑ i ∈ s, M i := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  exact norm_patchOperator_le (A i) (B i) (hM i hi) (hA i hi) (hB i hi)

/-- A common quadratic form bound gives the number of patches times
that bound for the full cutoff operator. -/
theorem norm_sum_patchOperator_le_card_mul (s : Finset ι)
    (A B : ∀ i, H →L[ℂ] Y i) {M : ℝ}
    (hM : 0 ≤ M)
    (hA : ∀ i ∈ s, ∀ z : Y i,
      (⟪z, A i ((A i).adjoint z)⟫_ℂ).re ≤ M * ‖z‖ ^ 2)
    (hB : ∀ i ∈ s, ∀ z : Y i,
      (⟪z, B i ((B i).adjoint z)⟫_ℂ).re ≤ M * ‖z‖ ^ 2) :
    ‖∑ i ∈ s, patchOperator (A i) (B i)‖ ≤ (s.card : ℝ) * M := by
  calc
    _ ≤ ∑ _i ∈ s, M :=
      norm_sum_patchOperator_le s A B (fun _ => M) (fun _ _ => hM) hA hB
    _ = (s.card : ℝ) * M := by
      rw [Finset.sum_const, nsmul_eq_mul]

end FinitePatches

end Gap
