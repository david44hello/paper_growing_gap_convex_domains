-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.Rotation

@[expose] public section

open MeasureTheory Set
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Gap

variable {d : ℕ}

/-- Surface area estimate for the directions discarded by the tangential cutoff.
The same constant must work for all widths and all unit wall normals. -/
def StripInput (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 →
    ∀ n : Space d, ‖n‖ = 1 →
      (surface d).real {p : Space d | |⟪p, n⟫| < 2 * δ} ≤ C * δ

private noncomputable def stripRadii (i : Fin d) (δ : ℝ) (j : Fin d) : ℝ :=
  if j = i then 2 * δ else 1

/-- The distinguished side has length `4 * δ`, and each other side has length two. -/
private theorem strip_box_volume (i : Fin d) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume (Icc (-stripRadii i δ) (stripRadii i δ))).toReal =
      4 * δ * 2 ^ (d - 1) := by
  have hle : -stripRadii i δ ≤ stripRadii i δ := by
    intro j
    apply neg_le_self
    unfold stripRadii
    split <;> positivity
  rw [Real.volume_Icc_pi_toReal hle, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i, (stripRadii i δ j - (-stripRadii i δ) j)) =
      2 ^ (d - 1) := by
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, (2 : ℝ) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        simp [stripRadii, (Finset.mem_erase.mp hj).1, one_add_one_eq_two]
      _ = _ := by simp [Finset.card_erase_of_mem]
  rw [hrest]
  simp only [Pi.neg_apply, stripRadii, ite_true]
  ring

/-- Radial contraction preserves the strip constraint in coordinate `i`.
The sphere condition bounds every other coordinate by one. -/
private theorem strip_cone_subset (i : Fin d) (δ : ℝ) :
    Ioo (0 : ℝ) 1 • ({p : Space d | |p i| < 2 * δ} ∩ Metric.sphere (0 : Space d) 1) ⊆
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Icc (-stripRadii i δ) (stripRadii i δ) := by
  rintro _ ⟨t, ht, p, ⟨hp, hs⟩, rfl⟩
  have hnorm : ‖p‖ = 1 := by simpa using hs
  have hc (j : Fin d) : |(t • p) j| ≤ stripRadii i δ j := by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans ?_
    unfold stripRadii
    split
    · subst j
      exact le_of_lt hp
    · simpa only [Real.norm_eq_abs, hnorm] using PiLp.norm_apply_le p j
  exact ⟨fun j => (abs_le.mp (hc j)).1, fun j => (abs_le.mp (hc j)).2⟩

/-- Passing to ordinary coordinates preserves volume. Finiteness of the enclosing
box justifies taking real values in the resulting measure inequality. -/
private theorem strip_cone_volume (i : Fin d) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume (Ioo (0 : ℝ) 1 •
      ({p : Space d | |p i| < 2 * δ} ∩ Metric.sphere (0 : Space d) 1))).toReal ≤
      4 * δ * 2 ^ (d - 1) := by
  have h := measure_mono (μ := volume) (strip_cone_subset i δ)
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    measurableSet_Icc.nullMeasurableSet] at h
  exact (ENNReal.toReal_mono measure_Icc_lt_top.ne h).trans_eq (strip_box_volume i hδ)

/-- Reflect the unit normal onto a coordinate axis and apply the cone formula.
Only nonnegativity of the width is needed for this estimate. -/
private theorem strip_measure_le (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ)
    {n : Space d} (hn : ‖n‖ = 1) :
    (surface d).real {p : Space d | |⟪p, n⟫| < 2 * δ} ≤
      (d : ℝ) * 4 * 2 ^ (d - 1) * δ := by
  let i : Fin d := ⟨0, hd⟩
  have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [EuclideanSpace.single]
  obtain ⟨e, he⟩ : ∃ e : Space d ≃ₗᵢ[ℝ] Space d, e n = EuclideanSpace.single i 1 :=
    ⟨_, Submodule.reflection_sub (hn.trans hi.symm)⟩
  have hpre : e ⁻¹' {p : Space d | |p i| < 2 * δ} =
      {p : Space d | |⟪p, n⟫| < 2 * δ} := by
    ext p
    have hcoord : (e p) i = ⟪p, n⟫ := by
      rw [← e.inner_map_map p n, he]
      simp [EuclideanSpace.inner_single_right]
    simp only [mem_preimage, mem_ofPred_eq, hcoord]
  have hm : MeasurableSet {p : Space d | |p i| < 2 * δ} :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.abs continuous_const).measurableSet
  rw [← hpre, (surface_measurePreserving e).measureReal_preimage hm.nullMeasurableSet,
    measureReal_def, surface_apply_cone hm, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    show Module.finrank ℝ (Space d) = d by simp [Space]]
  exact (mul_le_mul_of_nonneg_left (strip_cone_volume i hδ)
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)).trans_eq (by ring)

/-- Uniform strip estimate in the paper's dimension and cutoff range. -/
theorem strip_bound (hd : 2 ≤ d) : StripInput d := by
  refine ⟨(d : ℝ) * 4 * 2 ^ (d - 1), by positivity, ?_⟩
  intro δ hδ _ n hn
  exact strip_measure_le (by omega) hδ.le hn

end Gap
