-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Orbit
public import Gap.Rotation

@[expose] public section
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace Gap

variable {d : ℕ}

namespace SphereMotion

/-- The ordered plane generator sends the first axis to the second and the
second to minus the first when the axes differ. It vanishes on the diagonal. -/
def generator (i j : Fin d) : Space d →L[ℝ] Space d :=
  (EuclideanSpace.proj i).smulRight (EuclideanSpace.single j (1 : ℝ)) -
    (EuclideanSpace.proj j).smulRight (EuclideanSpace.single i (1 : ℝ))

theorem generator_apply (i j : Fin d) (p : Space d) :
    generator i j p =
      p i • EuclideanSpace.single j (1 : ℝ) - p j • EuclideanSpace.single i (1 : ℝ) :=
  rfl

theorem generator_sq {i j : Fin d} (h : i ≠ j) (p : Space d) :
    generator i j (generator i j p) =
      -(p j • EuclideanSpace.single j (1 : ℝ)) - p i • EuclideanSpace.single i (1 : ℝ) := by
  simp [generator_apply, h, h.symm]

private theorem generator_cube (i j : Fin d) (p : Space d) :
    generator i j (generator i j (generator i j p)) = -generator i j p := by
  by_cases h : i = j
  · subst j
    simp [generator_apply]
  rw [generator_sq h]
  simp [generator_apply, h, Ne.symm h]
  abel

private theorem skew (i j : Fin d) (x y : Space d) :
    ⟪x, generator i j y⟫ = -⟪generator i j x, y⟫ := by
  simp [generator_apply, inner_sub_right, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  ring

/-- For distinct indices the square of the generator is minus the plane
projection. The same polynomial in the generator handles coincident indices. -/
def rotation (i j : Fin d) (t : ℝ) : Space d →L[ℝ] Space d :=
  ContinuousLinearMap.id ℝ _ + Real.sin t • generator i j +
    (1 - Real.cos t) • (generator i j).comp (generator i j)

theorem rotation_apply (i j : Fin d) (t : ℝ) (p : Space d) :
    rotation i j t p = p + Real.sin t • generator i j p +
      (1 - Real.cos t) • generator i j (generator i j p) :=
  rfl

theorem generator_tangent (i j : Fin d) (p : Space d) :
    ⟪p, generator i j p⟫ = 0 := by
  have h := skew i j p p
  rw [real_inner_comm p (generator i j p)] at h
  linarith

/-- Skew symmetry and `A³ = -A` reduce the norm calculation to
`sin² t + cos² t = 1`, even for the zero generator. -/
theorem rotation_norm (i j : Fin d) (t : ℝ) (p : Space d) :
    ‖rotation i j t p‖ = ‖p‖ := by
  let A := generator i j
  have ht (x : Space d) : ⟪x, A x⟫ = 0 := generator_tangent i j x
  have h₂ : ⟪p, A (A p)⟫ = -⟪A p, A p⟫ := skew i j p (A p)
  have h₃ : ⟪A (A p), A (A p)⟫ = ⟪A p, A p⟫ := by
    have h := skew i j (generator i j (generator i j p)) (generator i j p)
    rw [generator_cube, inner_neg_left, neg_neg] at h
    exact h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  change ‖p + Real.sin t • A p + (1 - Real.cos t) • A (A p)‖ ^ 2 = ‖p‖ ^ 2
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [inner_add_left, real_inner_smul_right, real_inner_smul_left,
    ← real_inner_self_eq_norm_sq, ht, h₂, h₃]
  linear_combination ⟪A p, A p⟫ * Real.sin_sq_add_cos_sq t

/-- Finite dimensionality makes the linear isometry surjective, so the
surface measure invariance from `Gap.Rotation` applies. -/
theorem rotation_preserve (i j : Fin d) (t : ℝ) :
    MeasurePreserving (rotation i j t) (surface d) (surface d) := by
  let e : Space d →ₗᵢ[ℝ] Space d :=
    ⟨(rotation i j t).toLinearMap, rotation_norm i j t⟩
  exact surface_measurePreserving (e.toLinearIsometryEquiv rfl)

theorem rotation_deriv (i j : Fin d) (p : Space d) :
    HasDerivAt (fun t => rotation i j t p) (generator i j p) 0 := by
  have hs := ((Real.hasDerivAt_sin 0).smul_const (generator i j p)).const_add p
  have hc := ((Real.hasDerivAt_cos 0).const_sub 1).smul_const (generator i j (generator i j p))
  simp only [rotation_apply]
  simpa using! hs.add hc

end SphereMotion

open SphereMotion

/-- Coordinate plane rotations on the ambient space, preserving the surface
measure. All ordered pairs are used, including the constant diagonal motions. -/
def sphereFrame (d : ℕ) : Orbit.Frame (surface d) (Fin d × Fin d) where
  act k t := rotation k.1 k.2 t
  vf k := generator k.1 k.2
  at_zero k p := by simp [SphereMotion.rotation_apply]
  smooth k := by
    simp only [SphereMotion.rotation_apply]
    fun_prop
  vf_smooth k := (generator k.1 k.2).contDiff
  deriv k := rotation_deriv k.1 k.2
  preserve k := rotation_preserve k.1 k.2

theorem sphereFrame_vf (i j : Fin d) (p : Space d) :
    (sphereFrame d).vf (i, j) p =
      p i • EuclideanSpace.single j (1 : ℝ) - p j • EuclideanSpace.single i (1 : ℝ) :=
  generator_apply i j p

theorem sphereFrame_vf_diag (i : Fin d) (p : Space d) :
    (sphereFrame d).vf (i, i) p = 0 := by
  rw [sphereFrame_vf, sub_self]

theorem sphereFrame_tangent (k : Fin d × Fin d) (p : Space d) :
    ⟪p, (sphereFrame d).vf k p⟫ = 0 :=
  generator_tangent k.1 k.2 p

theorem sphereFrame_act_diag (i : Fin d) (t : ℝ) (p : Space d) :
    (sphereFrame d).act (i, i) t p = p := by
  change rotation i i t p = p
  simp [SphereMotion.rotation_apply, generator_apply]

/-- Only coordinates `i` and `j` change, by the standard oriented rotation. -/
theorem sphereFrame_act_of_ne {i j : Fin d} (h : i ≠ j) (t : ℝ) (p : Space d) :
    (sphereFrame d).act (i, j) t p =
      p + ((Real.cos t - 1) * p i - Real.sin t * p j) • EuclideanSpace.single i (1 : ℝ) +
        (Real.sin t * p i + (Real.cos t - 1) * p j) • EuclideanSpace.single j (1 : ℝ) := by
  change rotation i j t p = _
  rw [SphereMotion.rotation_apply, generator_sq h, generator_apply]
  module

/-- The derivative of a linear phase along a rotation is the signed minor
of the two coordinate rows, including the zero minor when `i = j`. -/
theorem sphereDiff_inner (i j : Fin d) (p v : Space d) :
    Orbit.diff (sphereFrame d) (i, j) (fun x => ⟪x, v⟫) p =
      p i * v j - p j * v i := by
  have h : (fun x : Space d => ⟪x, v⟫) = ⇑(innerSL ℝ v) :=
    funext fun x => real_inner_comm v x
  rw [Orbit.diff, h, ContinuousLinearMap.fderiv, innerSL_apply_apply, sphereFrame_vf]
  simp [inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right]

/-- Lagrange's identity for all ordered pairs, before restricting to the
sphere. Each unordered pair contributes two equal squares. -/
theorem sphereGradientSum_ambient (p v : Space d) :
    ∑ k, (Orbit.diff (sphereFrame d) k (fun x => ⟪x, v⟫) p)^2 =
      2 * (‖p‖^2 * ‖v‖^2 - ⟪v, p⟫^2) := by
  have hinner : ∑ i, p i * v i = ⟪v, p⟫ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have expand (i j : Fin d) : (p i * v j - p j * v i)^2 =
      (p i)^2 * (v j)^2 + (v i)^2 * (p j)^2 - 2 * (p i * v i) * (p j * v j) := by
    ring
  rw [Fintype.sum_prod_type]
  simp only [sphereDiff_inner, expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, hinner]
  ring

/-- On the unit sphere the rotation derivatives of `x ↦ ⟪x, v⟫` measure
twice the squared length of the tangential projection of `v`. -/
theorem sphereGradientSum (p v : Space d) (hp : ‖p‖ = 1) :
    ∑ i, (Orbit.diff (sphereFrame d) i (fun p => ⟪p, v⟫) p)^2 =
      2 * ‖v - ⟪v, p⟫ • p‖^2 := by
  rw [sphereGradientSum_ambient, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, hp, mul_one, sq_abs]
  ring

end Gap
