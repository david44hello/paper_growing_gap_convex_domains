-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Dilation
public import Gap.Index
public import Gap.Spectrum
public import Gap.Truncation

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace Pointwise ContDiff ENNReal
namespace Gap

variable {d n : ℕ} {U : Set (Space d)} {μ : Measure (Space d)} {e : ℕ → ℝ}

/-- The plus sign agrees with the phase q−p in the volume formula. -/
def indicatorTransform (U : Set (Space d)) (z : Space d) : ℂ :=
  ∫ x in U, Complex.exp ((⟪z,x⟫ : ℂ) * Complex.I)

def kernel (U : Set (Space d)) (p q : Space d) : ℂ :=
  ((1 - ⟪p,q⟫ : ℝ) : ℂ) * indicatorTransform U (q-p)

abbrev Density (μ : Measure (Space d)) := Lp ℂ 2 μ

def quadratic (U : Set (Space d)) (μ : Measure (Space d))
    (f : Density μ) : ℂ :=
  ∫ p, ∫ q, star (f p) * kernel U p q * f q ∂μ ∂μ

/-- The projection data for the unit-energy comparison on a given set of directions. -/
structure Projection (U : Set (Space d)) (μ : Measure (Space d)) (n : ℕ) where
  FormDomain : Type
  [add : AddCommGroup FormDomain]
  [modC : Module ℂ FormDomain]
  system : IndexSystem (Fin (closedCount U 1) → ℂ) (Density μ) (Fin n → ℂ) FormDomain
  dim_eq : system.dim = d
  volume_form : ∀ f, system.K f f = quadratic U μ f

/-- Linear realizations of finite diagonal quadratic forms on indices with nonzero entries. -/
def Diagonal (U : Set (Space d)) (μ : Measure (Space d)) (e : ℕ → ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ i ∈ s, e i ≠ 0) →
    ∃ L : (s → ℂ) →ₗ[ℂ] Density μ, ∀ a,
      (quadratic U μ (L a)).re = ∑ i : s, e i * ‖a i‖ ^ 2

theorem Projection.finite_test (P : Projection U μ n) (h : Diagonal U μ e)
    (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < e i) :
    closedCount U 1 + s.card ≤ n := by
  classical
  let S := P.system
  let : AddCommGroup P.FormDomain := P.add
  let : Module ℂ P.FormDomain := P.modC
  obtain ⟨L, hL⟩ := h s (fun i hi => (hs i hi).ne')
  have hpos (a : s → ℂ) (ha : a ≠ 0) : 0 < (S.K (L a) (L a)).re := by
    rw [show S.K (L a) (L a) = _ from P.volume_form _, hL]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hs _ j.property).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (hs _ i.property) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi))⟩
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra hne
    simpa [ha] using hpos a hne
  have hw : S.Positive (LinearMap.range L) := by
    rintro ⟨_, a, rfl⟩ hw
    exact hpos a (fun ha => hw (Subtype.ext (by simp [ha])))
  have hb := S.finrank_bound (LinearMap.range L) hw
  rw [LinearMap.finrank_range_of_inj hinj] at hb
  simpa using hb

theorem Projection.test_all (P : Projection U μ n) (h : Diagonal U μ e) :
    ∃ s : Finset ℕ, (∀ i, i ∈ s ↔ 0 < e i) ∧
      (s.card : ℝ) ≤ (n : ℝ) - closedCount U 1 := by
  classical
  have hfin : {i | 0 < e i}.Finite := by
    by_contra hi
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hi (n+1)
    have hb := P.finite_test h s fun _ hmem => hs hmem
    omega
  refine ⟨hfin.toFinset, fun i => by simp, ?_⟩
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast P.finite_test h hfin.toFinset (by simp)

/-- An upper bound `M` on approximating entries and a bound `err` on every
finite sum of absolute discrepancies from `e`. -/
def Truncated (e : ℕ → ℝ) (M err : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ i, a i ≤ M) ∧ ∀ s : Finset ℕ, ∑ i ∈ s, |e i - a i| ≤ err

structure ZeroTrace (U : Set (Space d)) (μ : Measure (Space d)) (e : ℕ → ℝ) : Prop where
  diag : Diagonal U μ e
  summable : Summable e
  zero : ∑' i, e i = 0

theorem ZeroTrace.hs_bound (h : ZeroTrace U μ e) (P : Projection U μ n)
    {M : ℝ} (hm : 0 ≤ M) (hn : ∀ i, |e i| ≤ M) :
    ∑' i, (e i)^2 ≤ 2 * M^2 * ((n : ℝ) - closedCount U 1) := by
  obtain ⟨s, hp, hb⟩ := P.test_all h.diag
  exact (trace_zero_hs hm h.summable h.zero hn s hp).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))

theorem ZeroTrace.trace_bound (h : ZeroTrace U μ e) (P : Projection U μ n)
    {M err : ℝ} (hm : 0 ≤ M) (ht : Truncated e M err) :
    (∑' i, |e i|) / 2 ≤ M * ((n : ℝ) - closedCount U 1) + err := by
  obtain ⟨s, hp, hb⟩ := P.test_all h.diag
  obtain ⟨a, ha, he⟩ := ht
  exact (positive_test h.summable h.zero s hp (fun i _ => ha i) (he s)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hb hm) _)

end Gap
