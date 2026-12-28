-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.BoundaryReduction
public import Gap.AreaScale
public import Gap.SlabWidth

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d : ℕ} {U : Set (Space d)}

/-- An inscribed ball and a finite equilibrium of supporting normals. -/
structure Contacts (U : Set (Space d)) where
  x : Space d
  r : ℝ
  pos : 0 < r
  ball : Metric.ball x r ⊆ U
  m : ℕ
  card : m ≤ d+1
  normal : Fin m → Space d
  unit : ∀ i, ‖normal i‖ = 1
  weight : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  balance : ∑ i, weight i • normal i = 0
  support : ∀ i, ∀ y ∈ U, ⟪normal i, y-x⟫ ≤ r

theorem Contacts.width (L : Contacts U) : Slab U ((d+1 : ℝ)*L.r) := by
  let V := (fun y => y-L.x) '' U
  have hs (i) : ∀ y ∈ V, ⟪L.normal i, y⟫ ≤ L.r := by
    rintro _ ⟨y,hy,rfl⟩
    exact L.support i y hy
  obtain ⟨v,hv,h⟩ := slab_of_contacts L.pos L.card V L.normal L.weight L.unit L.nonneg
    L.total L.balance hs
  refine ⟨v, hv, ⟪v,L.x⟫ - d * L.r, ?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := h (y-L.x) ⟨y,hy,rfl⟩
  rw [inner_sub_right] at h₁ h₂
  constructor <;> linarith

/-- Gauss–Green for the position field about the ball centre, and
support planes for the boundary measure. -/
structure Wall (U : Set (Space d)) (x : Space d) where
  σ : Measure (Space d)
  [finite : IsFiniteMeasure σ]
  normal : Space d → Space d
  total : σ.real univ = area U
  support : ∀ᵐ y ∂σ, ‖normal y‖ = 1 ∧ ∀ z ∈ U, ⟪normal y,z-y⟫ ≤ 0
  integrable : Integrable (fun y => ⟪normal y,y-x⟫) σ
  divergence : (∫ y, ⟪normal y,y-x⟫ ∂σ) = (d:ℝ) * vol U

theorem Contacts.area_bound (L : Contacts U) (W : Wall U L.x) :
    L.r * area U ≤ (d:ℝ) * vol U := by
  let : IsFiniteMeasure W.σ := W.finite
  have hle : ∀ᵐ y ∂W.σ, L.r ≤ ⟪W.normal y,y-L.x⟫ := by
    filter_upwards [W.support] with y hy
    by_contra! hlt
    let t := (max 0 ⟪W.normal y,y-L.x⟫ + L.r) / 2
    have hm : max 0 ⟪W.normal y,y-L.x⟫ < L.r := max_lt L.pos hlt
    have ht : t < L.r := by unfold t; linarith
    have ht' : 0 ≤ t := by unfold t; have := L.pos; positivity
    have hz : L.x + t • W.normal y ∈ Metric.ball L.x L.r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hy.1,
        Real.norm_eq_abs, abs_of_nonneg ht', mul_one]
      exact ht
    have hh := hy.2 _ (L.ball hz)
    rw [inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hy.1, one_pow, mul_one] at hh
    have hmax := le_max_right (0:ℝ) ⟪W.normal y,y-L.x⟫
    rw [inner_sub_right] at hlt hmax
    unfold t at hh
    rw [inner_sub_right] at hh
    linarith
  have h := integral_mono_ae (integrable_const L.r) W.integrable hle
  rwa [integral_const, smul_eq_mul, W.total, mul_comm, W.divergence] at h

structure ConvexGeometry (d : ℕ) : Prop where
  contacts : ∀ {U : Set (Space d)}, Domain U → Convex ℝ U → Nonempty (Contacts U)
  wall : ∀ {U : Set (Space d)}, Domain U → Convex ℝ U → ∀ x, Nonempty (Wall U x)
  interval : ∀ {U : Set (Space d)} {w : ℝ}, Domain U → 0 < w → Slab U w →
    Real.pi^2 ≤ w^2 * dir U 1

def convexFamily (d : ℕ) : Set (Set (Space d)) := {U | Domain U ∧ Convex ℝ U}

def SlabConclusion (d : ℕ) : Prop :=
  ∀ {H : ℝ}, 0 < H → ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → ∀ k : ℝ, 0 < k →
    Slab U (H/k) → GapBound U k (c * vol U * k^d)

/-- An intermediate estimate in the large-inball argument, before trace duality.
No estimate on the positive index is included. -/
def ChordPairing (d : ℕ) : Prop :=
  ∃ B C m : ℝ, 0 < B ∧ 0 < C ∧ 0 < m ∧
    ∀ U ∈ convexFamily d, ∀ L : Contacts U, ∀ R : Resolution U (surface d),
      ∃ I : ℝ, |I - m * area U| ≤ C * area U / L.r ∧ Nonempty (PairTest R B I)

theorem volume_cost (hd : 2 ≤ d) (G : ConvexGeometry d)
    (hU : Domain U) (hc : Convex ℝ U) (L : Contacts U) (hl : dir U 1 ≤ 1) :
    Real.pi / (((d:ℝ)+1)*d) * area U ≤ vol U := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr := L.pos
  have hw : 0 < ((d:ℝ)+1)*L.r := by positivity
  have hh := (G.interval hU hw L.width).trans (mul_le_of_le_one_right (sq_nonneg _) hl)
  have hlow := (sq_le_sq₀ Real.pi_pos.le hw.le).mp hh
  obtain ⟨W⟩ := G.wall hU hc L.x
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hlow (area_nonneg U),
    mul_le_mul_of_nonneg_left (L.area_bound W) (show 0 ≤ (d:ℝ)+1 by positivity)]

theorem convex_unit (hd : 2 ≤ d) (S : SpectralInput d) (T : TraceLaw d)
    (G : ConvexGeometry d) (V : SlabConclusion d)
    (A : CutoffFamily (convexFamily d)) (P : ChordPairing d) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      dir U 1 ≤ 1 → GapBound U 1 (c * area U) := by
  obtain ⟨B,C,m,hB,hC,hm,hpair⟩ := P
  obtain ⟨c,hc,ht⟩ := index_from_test S T A hB (half_pos hm)
  let r₀ := 2*C/m
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  obtain ⟨a,ha,hs⟩ := V (show 0 < ((d:ℝ)+1)*r₀ by positivity)
  let q := Real.pi / (((d:ℝ)+1)*d)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨min c (a*q), by positivity, ?_⟩
  intro U hU hconv hl
  have hf : U ∈ convexFamily d := ⟨hU,hconv⟩
  obtain ⟨L⟩ := G.contacts hU hconv
  rcases le_total r₀ L.r with hlarge | hsmall
  · apply GapBound.weaken (t := c * area U) _ (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (area_nonneg U))
    apply ht U hf hU
    intro R
    obtain ⟨I,hI,hp⟩ := hpair U hf L R
    exact ⟨I, pair_large hm (area_nonneg _) L.pos hlarge hI, hp⟩
  · obtain ⟨v,hv,z,hz⟩ := L.width
    have hw : Slab U ((((d:ℝ)+1)*r₀)/1) := by
      rw [div_one]
      refine ⟨v,hv,z,fun x hx => ⟨(hz x hx).1, (hz x hx).2.trans ?_⟩⟩
      gcongr
    have hb := hs U hU 1 one_pos hw
    rw [one_pow, mul_one] at hb
    apply hb.weaken
    refine (mul_le_mul_of_nonneg_right (min_le_right c (a*q)) (area_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (volume_cost hd G hU hconv L hl) ha.le

theorem convex_count (hd : 2 ≤ d) (S : SpectralInput d) (T : TraceLaw d)
    (G : ConvexGeometry d) (V : SlabConclusion d)
    (A : CutoffFamily (convexFamily d)) (P : ChordPairing d) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set (Space d), Domain U → Convex ℝ U →
      ∀ k : ℝ, 0 < k → dir U 1 ≤ k^2 → GapBound U k (c * area U * k^(d-1)) := by
  obtain ⟨c,hc,h⟩ := convex_unit hd S T G V A P
  refine ⟨c,hc,fun U hU hconv k hk hl => ?_⟩
  apply unit_to_frequency (spectralScaling d) hU hk
  have hb := h _ (hU.dilate hk) (hconv.smul k)
    (unit_low_of_count hd hU hk (spectralScaling d) hl)
  rwa [area_dilate hd hk, ← mul_assoc] at hb

end Gap
