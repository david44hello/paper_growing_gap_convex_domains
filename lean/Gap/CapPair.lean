-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace BigOperators
namespace Gap

theorem small_tau {H : ℝ} (hH : 0 < H) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1/4 ∧ 2*τ*H < 1 := by
  let τ : ℝ := 1 / (8 * (H + 1))
  have hden : 0 < 8 * (H + 1) := by positivity
  have hτ : 0 < τ := by
    dsimp [τ]
    positivity
  have hτeq : τ * (8 * (H + 1)) = 1 := by
    dsimp [τ]
    exact div_mul_cancel₀ 1 (ne_of_gt hden)
  refine ⟨τ, hτ, ?_, ?_⟩
  · change 1 / (8 * (H + 1)) < (1 : ℝ) / 4
    apply (div_lt_iff₀ hden).2
    nlinarith
  · nlinarith

theorem cap_centers {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u, v⟫ = 0)
    {τ : ℝ} (hτ : 0 < τ) (ht : τ < 1/4) :
    ∃ p q : E, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p,v⟫ = -τ/2 ∧ ⟪q,v⟫ = τ/2 ∧
      q - p = τ • v ∧ p ≠ q ∧ p ≠ -q := by
  have hrad : 0 < 1 - τ ^ 2 / 4 := by
    nlinarith [mul_pos hτ (sub_pos.mpr ht)]
  let c : ℝ := Real.sqrt (1 - τ ^ 2 / 4)
  have hc : 0 < c := Real.sqrt_pos.2 hrad
  have hc_sq : c ^ 2 = 1 - τ ^ 2 / 4 :=
    Real.sq_sqrt (le_of_lt hrad)
  have huu : ⟪u, u⟫ = (1 : ℝ) := by
    simp [hu]
  have hvv : ⟪v, v⟫ = (1 : ℝ) := by
    simp [hv]
  have hvu : ⟪v, u⟫ = 0 := by
    rw [real_inner_comm]
    exact ho
  have hnorm (a b : ℝ) :
      ‖a • u + b • v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, huu, hvv, ho, hvu]
    ring
  let p : E := c • u + (-τ / 2) • v
  let q : E := c • u + (τ / 2) • v
  have hp_norm : ‖p‖ = 1 := by
    have hs : ‖p‖ ^ 2 = 1 := by
      calc
        ‖p‖ ^ 2 = c ^ 2 + (-τ / 2) ^ 2 := hnorm c (-τ / 2)
        _ = 1 := by nlinarith [hc_sq]
    nlinarith [norm_nonneg p]
  have hq_norm : ‖q‖ = 1 := by
    have hs : ‖q‖ ^ 2 = 1 := by
      calc
        ‖q‖ ^ 2 = c ^ 2 + (τ / 2) ^ 2 := hnorm c (τ / 2)
        _ = 1 := by nlinarith [hc_sq]
    nlinarith [norm_nonneg q]
  have hpv : ⟪p, v⟫ = -τ / 2 := by
    simp only [p, inner_add_left, real_inner_smul_left, ho, hvv,
      mul_zero, mul_one, zero_add]
  have hqv : ⟪q, v⟫ = τ / 2 := by
    simp only [q, inner_add_left, real_inner_smul_left, ho, hvv,
      mul_zero, mul_one, zero_add]
  have hpu : ⟪p, u⟫ = c := by
    simp only [p, inner_add_left, real_inner_smul_left, huu, hvu,
      mul_one, mul_zero, add_zero]
  have hqu : ⟪q, u⟫ = c := by
    simp only [q, inner_add_left, real_inner_smul_left, huu, hvu,
      mul_one, mul_zero, add_zero]
  have hdiff : q - p = τ • v := by
    calc
      q - p = (τ / 2) • v - (-τ / 2) • v := by
        dsimp [p, q]
        abel
      _ = (τ / 2 - (-τ / 2)) • v := by rw [sub_smul]
      _ = τ • v := by
        congr 1
        ring
  refine ⟨p, q, hp_norm, hq_norm, hpv, hqv, hdiff, ?_, ?_⟩
  · intro he
    have h : ⟪p, v⟫ = ⟪q, v⟫ :=
      congrArg (fun x : E => ⟪x, v⟫) he
    rw [hpv, hqv] at h
    linarith
  · intro he
    have h : ⟪p, u⟫ = -⟪q, u⟫ := by
      rw [he, inner_neg_left]
    rw [hpu, hqu] at h
    linarith

theorem slab_cos {H τ t a b : ℝ} (hτ : 0 < τ) (hH : 2*τ*H < 1)
    (ht : |t - τ| < τ/2) (hab : |a-b| ≤ H) :
    0 < Real.cos 1 ∧ Real.cos 1 ≤ Real.cos (t * (a-b)) := by
  have hH_nonneg : 0 ≤ H := (abs_nonneg (a - b)).trans hab
  have ht_bounds := abs_lt.mp ht
  have ht_pos : 0 < t := by
    linarith [ht_bounds.1]
  have ht_upper : t < 2 * τ := by
    linarith [ht_bounds.2]
  have habs : |t * (a - b)| < 1 := by
    rw [abs_mul, abs_of_pos ht_pos]
    calc
      t * |a - b| ≤ t * H :=
        mul_le_mul_of_nonneg_left hab (le_of_lt ht_pos)
      _ ≤ 2 * τ * H :=
        mul_le_mul_of_nonneg_right (le_of_lt ht_upper) hH_nonneg
      _ < 1 := hH
  have hpi : (1 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_three]
  have hcos_pos : 0 < Real.cos 1 := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_gt_three]
  have hcos_le : Real.cos 1 ≤ Real.cos |t * (a - b)| := by
    apply Real.strictAntiOn_cos.antitoneOn
    · exact ⟨abs_nonneg _, (le_of_lt habs).trans (le_of_lt hpi)⟩
    · exact ⟨by norm_num, le_of_lt hpi⟩
    · exact le_of_lt habs
  refine ⟨hcos_pos, ?_⟩
  simpa only [Real.cos_abs] using hcos_le

end Gap
