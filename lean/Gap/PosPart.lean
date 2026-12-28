-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

/-!
# The strict positive subspace of the energy form

The only analytic input is a bounded complex linear map `J` between Hilbert spaces.
In the slab argument the domain carries the sum of the mass and gradient energies,
and `J` sends a vector to its mass component. We use the algebraic range of the
positive part. No closed-range or compactness hypothesis is needed for the sign
and orthogonality results. Finite dimension is used only to project onto that range.
-/

@[expose] public section
noncomputable section
open scoped InnerProductSpace InnerProduct ComplexConjugate

namespace Gap
namespace PosPart

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The energy form, conjugate-linear in its first variable. -/
def form (J : H →L[ℂ] L) : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
  (2 : ℂ) • (((innerₛₗ ℂ).comp J.toLinearMap).compl₂ J.toLinearMap) - innerₛₗ ℂ

theorem form_apply (J : H →L[ℂ] L) (x y : H) :
    form J x y = 2 * ⟪J x, J y⟫_ℂ - ⟪x, y⟫_ℂ := rfl

theorem form_isSymm (J : H →L[ℂ] L) : (form J).IsSymm := by
  refine ⟨fun x y => ?_⟩
  simp only [form_apply, map_sub, map_mul, map_ofNat, inner_conj_symm]

variable [CompleteSpace H] [CompleteSpace L]

/-- The self-adjoint representative of the form, with the cut at zero. -/
def operator (J : H →L[ℂ] L) : H →L[ℂ] H :=
  (J† ∘L J) + (J† ∘L J) - 1

theorem operator_isSelfAdjoint (J : H →L[ℂ] L) : IsSelfAdjoint (operator J) := by
  have h := (ContinuousLinearMap.isPositive_adjoint_comp_self J).isSelfAdjoint
  exact (h.add h).sub (by simp [IsSelfAdjoint])

theorem form_eq_inner (J : H →L[ℂ] L) (x y : H) :
    form J x y = ⟪operator J x, y⟫_ℂ := by
  change form J x y = ⟪(J†) (J x) + (J†) (J x) - x, y⟫_ℂ
  rw [form_apply, inner_sub_left, inner_add_left, J.adjoint_inner_left, two_mul]

/-- The strict positive space is the actual range, with no closure taken. -/
def space (J : H →L[ℂ] L) : Submodule ℂ H := (operator J)⁺.range

private theorem posPart_positive (A : H →L[ℂ] H) : A⁺.IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg A)

private theorem operator_apply (J : H →L[ℂ] L) (x : H) :
    operator J x = (operator J)⁺ x - (operator J)⁻ x := by
  exact DFunLike.congr_fun (CFC.posPart_sub_negPart _ (operator_isSelfAdjoint J)).symm x

theorem operator_on_space (J : H →L[ℂ] L) {y : H} (hy : y ∈ space J) :
    operator J y = (operator J)⁺ y := by
  obtain ⟨z, hz⟩ := hy
  change (operator J)⁺ z = y at hz
  subst y
  have hzero : (operator J)⁻ ((operator J)⁺ z) = 0 :=
    DFunLike.congr_fun (CFC.negPart_mul_posPart (operator J)) z
  rw [operator_apply, hzero, sub_zero]

/-- In the factorization `P = R† R`, the form of `P` is the inner product of the
images under `R`. A null vector is therefore orthogonal to the whole range of `P`. -/
private theorem strict_on_range {P : H →L[ℂ] H} (hP : 0 ≤ P)
    {y : H} (hy : y ∈ P.range) (hne : y ≠ 0) : 0 < (⟪P y, y⟫_ℂ).re := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  have pairing (v w : H) : ⟪P v, w⟫_ℂ = ⟪R v, R w⟫_ℂ := by
    rw [hR]
    exact R.adjoint_inner_left w (R v)
  rw [pairing]
  apply (re_inner_self_pos (𝕜 := ℂ)).mpr
  intro h
  obtain ⟨z, hz⟩ := hy
  change P z = y at hz
  apply hne
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    ⟪y, y⟫_ℂ = ⟪P z, y⟫_ℂ := by rw [hz]
    _ = 0 := by rw [pairing, h, inner_zero_right]

theorem positive (J : H →L[ℂ] L) (y : H) (hy : y ∈ space J) (hne : y ≠ 0) :
    0 < (form J y y).re := by
  rw [form_eq_inner, operator_on_space J hy]
  exact strict_on_range (CFC.posPart_nonneg _) hy hne

theorem mem_orthogonal_iff (J : H →L[ℂ] L) (x : H) :
    x ∈ (space J)ᗮ ↔ (operator J)⁺ x = 0 := by
  have h : ((operator J)⁺)† = (operator J)⁺ := (posPart_positive _).isSelfAdjoint
  rw [space, ContinuousLinearMap.orthogonal_range, h]
  rfl

theorem complement (J : H →L[ℂ] L) {x : H} (hx : x ∈ (space J)ᗮ) :
    (form J x x).re ≤ 0 ∧ ∀ y ∈ space J, form J y x = 0 := by
  have hzero := (mem_orthogonal_iff J x).mp hx
  constructor
  · have hn := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.negPart_nonneg (operator J))
    rw [form_eq_inner, operator_apply, hzero, zero_sub, inner_neg_left, Complex.neg_re]
    exact neg_nonpos.mpr (hn.re_inner_nonneg_left x)
  · intro y hy
    rw [form_eq_inner, operator_on_space J hy]
    exact Submodule.inner_right_of_mem_orthogonal (show (operator J)⁺ y ∈ space J from ⟨y, rfl⟩) hx

/-- The two orthogonality tests agree even when the positive space is infinite
dimensional. Testing against `y = A⁺ x` gives `‖y‖² = -re ⟪A⁺ x, x⟫`. -/
theorem orthogonal_iff (J : H →L[ℂ] L) (x : H) :
    x ∈ (space J)ᗮ ↔ ∀ y ∈ space J, ⟪J y, J x⟫_ℂ = 0 := by
  constructor
  · intro hx y hy
    have hf := (complement J hx).2 y hy
    rw [form_apply, Submodule.inner_right_of_mem_orthogonal hy hx, sub_zero] at hf
    exact (mul_eq_zero.mp hf).resolve_left two_ne_zero
  · intro hJ
    let y := (operator J)⁺ x
    have hy : y ∈ space J := ⟨x, rfl⟩
    have h : ⟪y, y⟫_ℂ = -⟪y, x⟫_ℂ := calc
      ⟪y, y⟫_ℂ = ⟪(operator J)⁺ y, x⟫_ℂ :=
        ((posPart_positive (operator J)).inner_left_eq_inner_right y x).symm
      _ = -⟪y, x⟫_ℂ := by
        rw [← operator_on_space J hy, ← form_eq_inner, form_apply, hJ y hy, mul_zero, zero_sub]
    apply (mem_orthogonal_iff J x).mpr
    apply (re_inner_self_nonpos (𝕜 := ℂ) (x := y)).mp
    change (⟪y, y⟫_ℂ).re ≤ 0
    rw [h, Complex.neg_re]
    exact neg_nonpos.mpr ((posPart_positive (operator J)).re_inner_nonneg_left x)

theorem complement_of_orthogonal (J : H →L[ℂ] L) (x : H)
    (hx : ∀ y ∈ space J, ⟪J y, J x⟫_ℂ = 0) :
    (form J x x).re ≤ 0 ∧ ∀ y ∈ space J, form J y x = 0 :=
  complement J ((orthogonal_iff J x).mpr hx)

/-- The sign and mixed-term conclusions require only the two Hilbert spaces and `J`. -/
theorem exists_splitting (J : H →L[ℂ] L) :
    ∃ Y : Submodule ℂ H, (∀ y ∈ Y, y ≠ 0 → 0 < (form J y y).re) ∧
      ∀ x : H, (∀ y ∈ Y, ⟪J y, J x⟫_ℂ = 0) →
        (form J x x).re ≤ 0 ∧ ∀ y ∈ Y, form J y x = 0 :=
  ⟨space J, positive J, complement_of_orthogonal J⟩

section Projection

variable (J : H →L[ℂ] L) [FiniteDimensional ℂ (space J)]

/-- Finite dimension supplies the orthogonal projection onto the actual range. -/
def projection : H →ₗ[ℂ] space J := (space J).orthogonalProjectionOnto.toLinearMap

@[simp] theorem projection_apply_coe (y : space J) : projection J (y : H) = y :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y

theorem projection_eq_zero_iff (x : H) :
    projection J x = 0 ↔ ∀ y ∈ space J, ⟪J y, J x⟫_ℂ = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.trans (orthogonal_iff J x)

theorem projection_complement {x : H} (hx : projection J x = 0) :
    (form J x x).re ≤ 0 ∧ ∀ y ∈ space J, form J y x = 0 :=
  complement_of_orthogonal J x ((projection_eq_zero_iff J x).mp hx)

end Projection

/-- Choose the space before proving it finite dimensional. Once a dimension
bound is available, the projection is onto this same space and its kernel
is characterized by the inner product in the target of `J`. -/
theorem exists_splitting_with_projection (J : H →L[ℂ] L) :
    ∃ Y : Submodule ℂ H, (∀ y ∈ Y, y ≠ 0 → 0 < (form J y y).re) ∧
      (∀ x : H, (∀ y ∈ Y, ⟪J y, J x⟫_ℂ = 0) →
        (form J x x).re ≤ 0 ∧ ∀ y ∈ Y, form J y x = 0) ∧
      (FiniteDimensional ℂ Y → ∃ Q : H →ₗ[ℂ] Y,
        (∀ y : Y, Q (y : H) = y) ∧ (∀ x : H, Q x = 0 ↔ ∀ y ∈ Y, ⟪J y, J x⟫_ℂ = 0)) := by
  refine ⟨space J, positive J, complement_of_orthogonal J, ?_⟩
  intro hfin
  exact ⟨projection J, projection_apply_coe J, projection_eq_zero_iff J⟩

end PosPart
end Gap
