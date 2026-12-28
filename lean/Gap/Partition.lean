-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Definitions
public import Gap.FixedPatch
public import Gap.Tangent

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

open Metric FixedPatch
variable {d k : ℕ} {δ η : ℝ}

/-- A bounded measurable set of finite codimension-one Hausdorff measure and a measurable
unit vector field. The application uses the reduced boundary and its normal. -/
structure Boundary (d : ℕ) where
  B : Set (Space d)
  N : Space d → Space d
  measurable : MeasurableSet B
  bounded : Bornology.IsBounded B
  finite : μH[(d-1 : ℕ)] B < ⊤
  normal : Measurable N
  unit : ∀ x, ‖N x‖ = 1

namespace Boundary

variable (W : Boundary d)

def measure (α : ℝ) : Measure (Space d) :=
  ENNReal.ofReal α • (μH[(d-1 : ℕ)]).restrict W.B

instance (α : ℝ) : IsFiniteMeasure (W.measure α) := by
  constructor
  rw [measure, smul_apply, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top W.finite

theorem carried (α : ℝ) : ∀ᵐ x ∂W.measure α, x ∈ W.B :=
  Measure.ae_smul_measure (ae_restrict_mem W.measurable) _

def scaled (W : Boundary d) (r : ℝ) (hr : 0 < r) : Boundary d where
  B := r • W.B
  N := fun x => W.N (r⁻¹ • x)
  measurable := W.measurable.const_smul_of_ne_zero hr.ne'
  bounded := W.bounded.smul₀ r
  finite := by
    rw [Measure.hausdorffMeasure_smul₀ (by positivity) hr.ne']
    exact ENNReal.mul_lt_top (by finiteness) W.finite
  normal := W.normal.comp (measurable_id.const_smul r⁻¹)
  unit := fun _ => W.unit _

theorem measure_piece (α : ℝ) {S : Set (Space d)} (hS : MeasurableSet S) (hsub : S ⊆ W.B) :
    W.measure α S = ENNReal.ofReal α * μH[(d-1 : ℕ)] S := by
  rw [measure, smul_apply, Measure.restrict_apply hS, inter_eq_self_of_subset_left hsub]
  rfl

theorem measure_total (α : ℝ) :
    W.measure α univ = ENNReal.ofReal α * μH[(d-1 : ℕ)] W.B := by
  rw [measure, smul_apply, Measure.restrict_apply_univ]
  rfl

/-- d-dimensional dilations scale the codimension-one boundary measure by
the power d−1, including on measurable subpieces. -/
theorem scaled_piece {r : ℝ} (hr : 0 < r) (α : ℝ) {S : Set (Space d)}
    (hS : MeasurableSet S) (hsub : S ⊆ W.B) :
    ((W.scaled r hr).measure α).restrict (r • S) =
      ENNReal.ofReal (r^(d-1)) • ((W.measure α).restrict S).map (fun x => r • x) := by
  ext t ht
  let s := (fun x : Space d => r • x) ⁻¹' t ∩ S
  have hmap : Measurable (fun x : Space d => r • x) := measurable_id.const_smul r
  have hm : MeasurableSet s := (hmap ht).inter hS
  have hb : s ⊆ W.B := fun _ hx => hsub hx.2
  have he : t ∩ (r • S) = r • s := by
    ext x
    constructor
    · rintro ⟨hx,y,hy,rfl⟩
      exact ⟨y,⟨hx,hy⟩,rfl⟩
    · rintro ⟨y,⟨hx,hy⟩,rfl⟩
      exact ⟨hx,y,hy,rfl⟩
  rw [Measure.restrict_apply ht, he,
    (W.scaled r hr).measure_piece α (hm.const_smul_of_ne_zero hr.ne') (Set.image_mono hb),
    smul_apply, Measure.map_apply hmap ht,
    Measure.restrict_apply (hmap ht), W.measure_piece α hm hb,
    Measure.hausdorffMeasure_smul₀ (by positivity) hr.ne']
  have he' : ((‖r‖₊ ^ ((d - 1 : ℕ) : ℝ) : NNReal) : ℝ≥0∞) = ENNReal.ofReal (r^(d-1)) := by
    rw [NNReal.rpow_natCast, ENNReal.coe_pow, ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hr]
  change ENNReal.ofReal α * (((‖r‖₊ ^ ((d-1:ℕ) : ℝ) : NNReal) : ℝ≥0∞) *
    μH[(d-1 : ℕ)] s) = ENNReal.ofReal (r^(d-1)) * (ENNReal.ofReal α * μH[(d-1 : ℕ)] s)
  rw [he', mul_left_comm]

/-- Flatness and normal control on each of a disjoint family of pieces.
The number of pieces does not depend on a later dilation. -/
structure Pieces (δ η : ℝ) (k : ℕ) where
  part : Fin k → Set (Space d)
  measurable : ∀ i, MeasurableSet (part i)
  subset : (⋃ i, part i) ⊆ W.B
  disjoint : Pairwise (fun i j => Disjoint (part i) (part j))
  loss : μH[(d-1 : ℕ)] (W.B \ ⋃ i, part i) ≤ ENNReal.ofReal η * μH[(d-1 : ℕ)] W.B
  near : ∀ i, ∀ x ∈ part i, ∀ y ∈ part i, dist (W.N x) (W.N y) ≤ δ/4
  flat : ∀ i, ∀ x ∈ part i, ∀ y ∈ part i, |⟪W.N x,y-x⟫| ≤ δ/4 * dist x y

variable {W}

namespace Pieces

variable (P : W.Pieces δ η k)

def kept := ⋃ i, P.part i

theorem measurable_kept : MeasurableSet P.kept := MeasurableSet.iUnion P.measurable

theorem discard (α : ℝ) :
    W.measure α P.keptᶜ ≤ ENNReal.ofReal η * W.measure α univ := by
  rw [W.measure_total, measure, smul_apply, Measure.restrict_apply P.measurable_kept.compl,
    inter_comm, ← Set.sdiff_eq]
  exact (mul_le_mul_right P.loss _).trans_eq (mul_left_comm _ _ _)

theorem part_growth (hδ : 0 < δ) (hδ' : δ < 1/8) (i : Fin k)
    (z : Space d) {a : ℝ} (ha : 0 < a) :
    μH[(d-1 : ℕ)] (P.part i ∩ ball z a) ≤ areaConstant d * ENNReal.ofReal (a^(d-1)) := by
  rcases (P.part i).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · simp [he]
  have hv := W.unit x
  obtain ⟨g,hl,_,_,hg⟩ := projection_inverse hv (by positivity : 0 ≤ δ/4) (by linarith)
    (P.flat i) (P.near i x hx)
  exact area_le_of_inverse hv (by positivity) (by linarith) hl hg z ha

def scaled (P : W.Pieces δ η k) {r : ℝ} (hr : 0 < r) : (W.scaled r hr).Pieces δ η k where
  part i := r • P.part i
  measurable i := (P.measurable i).const_smul_of_ne_zero hr.ne'
  subset := (dilated_partition hr P.subset P.loss P.disjoint P.measurable).1
  disjoint := (dilated_partition hr P.subset P.loss P.disjoint P.measurable).2.2.1
  loss := (dilated_partition hr P.subset P.loss P.disjoint P.measurable).2.1
  near := by
    rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa only [Boundary.scaled, inv_smul_smul₀ hr.ne'] using P.near i x hx y hy
  flat := by
    rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simp only [Boundary.scaled, inv_smul_smul₀ hr.ne', ← smul_sub,
      real_inner_smul_right, abs_mul, dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
    rw [mul_left_comm (δ/4)]
    exact mul_le_mul_of_nonneg_left (P.flat i x hx y hy) hr.le

end Pieces

def Supporting (W : Boundary d) : Prop :=
  ∀ x ∈ W.B, ∀ y ∈ W.B, ⟪W.N x,y-x⟫ ≤ 0

theorem uniform_convex_pieces (d : ℕ) (hδ : 0 < δ) :
    ∃ k, ∀ W : Boundary d, W.Supporting → ∀ η : ℝ, ∃ P : W.Pieces δ η k, P.kept = W.B := by
  obtain ⟨k,Q,hcov,hdis,hm,hnear⟩ := partition_by_normals
    (S := sphere (0 : Space d) 1) (N := id) isClosed_sphere.measurableSet isBounded_sphere
    measurable_id (fun x hx => by simpa [mem_sphere] using hx)
    (by norm_num : (0:ℝ) < 1) (by positivity : 0 < δ/4)
  refine ⟨k,?_⟩
  intro W hs η
  let P := fun i => W.B ∩ W.N ⁻¹' Q i
  have heq : (⋃ i, P i) = W.B := by
    refine Set.Subset.antisymm (iUnion_subset fun i => inter_subset_left) ?_
    intro x hx
    have hv : W.N x ∈ ⋃ i, Q i := by rw [hcov]; simp [W.unit]
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  have hn : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, dist (W.N x) (W.N y) ≤ δ/4 :=
    fun i x hx y hy => (hnear i _ hx.2 _ hy.2).2.le
  refine ⟨⟨P,fun i => W.measurable.inter (W.normal (hm i)),heq.le,?_,?_,hn,?_⟩,heq⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (hdis hij) hx.2 hy.2
  · simp [heq]
  · intro i x hx y hy
    have hpos : 0 ≤ ⟪W.N y,y-x⟫ := by
      rw [← neg_sub x y, inner_neg_right]
      exact neg_nonneg.mpr (hs y hy.1 x hx.1)
    have ht := hn i y hy x hx
    rw [dist_eq_norm] at ht
    rw [dist_comm, dist_eq_norm]
    exact (support_patch hpos (hs x hx.1 y hy.1) ht).2

def Tangent (W : Boundary d) (U : Set (Space d)) : Prop :=
  ∀ᵐ x ∂(μH[(d-1 : ℕ)]).restrict W.B, Tendsto (indicatorError U x (W.N x)) atTop (𝓝 0)

theorem fixed_pieces (W : Boundary d) {U : Set (Space d)} (hU : Domain U)
    (ht : W.Tangent U) (hδ : 0 < δ) (hδ' : δ < 1/8) (hη : 0 < η) :
    ∃ k, Nonempty (W.Pieces δ η k) := by
  obtain ⟨ε,t,_,_,_,k,P,hsub,hloss,hdis,hp⟩ := fixed_boundary_patches
    hU.isOpen.measurableSet W.measurable W.bounded W.finite W.normal
    (ae_of_all _ W.unit) ht hδ hδ' hη
  exact ⟨k,⟨⟨P,fun i => (hp i).measurable,hsub,hdis,hloss,
    fun i x hx y hy => ((hp i).close x hx y hy).2.le,fun i => (hp i).flat⟩⟩⟩

end Boundary
end Gap
