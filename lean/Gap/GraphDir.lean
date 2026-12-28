-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gap.Analysis
public import Gap.GraphSmooth
public import Gap.UnitInputs

/-!
# Dirichlet modes in the graph space

The real Dirichlet form domain is a completion of compactly supported tests.
We compare its norm and its L² pairing with those of smooth complex jets, then
pass to the completion. No boundary regularity is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Manifold PaperLib.RiemannianGeometry
open scoped Manifold ContDiff HeatDomain ComplexConjugate

namespace Gap
namespace Graph

variable {d : ℕ} {U : Set (Space d)}

private abbrev Test (U : Set (Space d)) := ↥(HeatDomain.testFunctions U)

private def complexTest (a : Test U) : Space d → ℂ := Complex.ofRealCLM ∘ a.val

private theorem complexTest_smooth (a : Test U) : ContDiff ℝ ∞ (complexTest a) :=
  Complex.ofRealCLM.contDiff.comp a.property.1

private def testJet (hU : Domain U) (a : Test U) := res hU (complexTest a)

private theorem testJet_jet (hU : Domain U) (a : Test U) :
    Jet U (complexTest a) (testJet hU a).val :=
  res_jet hU ((complexTest_smooth a).of_le (by simp))

private theorem testJet_core (hU : Domain U) (a : Test U) :
    ∃ g : Space d → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      Jet U g (testJet hU a).val := by
  refine ⟨complexTest a, complexTest_smooth a, a.property.2.1.comp_left rfl, ?_,
    testJet_jet hU a⟩
  refine Set.Subset.trans (closure_mono ?_) a.property.2.2
  intro x hx
  exact fun h => hx (by simp [complexTest, h])

private theorem testJet_add (hU : Domain U) (a b : Test U) :
    testJet hU (a + b) = testJet hU a + testJet hU b := by
  have ha : complexTest (a + b) = complexTest a + complexTest b := by
    ext x
    simp [complexTest]
  unfold testJet
  rw [ha, res_add hU _ _ ((complexTest_smooth a).of_le (by simp))
    ((complexTest_smooth b).of_le (by simp))]

private def partialTest (a : Test U) (i : Fin d) (x : Space d) : ℝ :=
  fderiv ℝ a.val x (EuclideanSpace.single i 1)

private theorem testJet_deriv (hU : Domain U) (a : Test U) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict U, grad (testJet hU a).val i x = (partialTest a i x : ℂ) := by
  filter_upwards [(testJet_jet hU a).deriv i] with x hx
  rw [hx, complexTest, fderiv_comp x Complex.ofRealCLM.differentiableAt
    (a.property.1.differentiable (by simp) x), ContinuousLinearMap.fderiv]
  rfl

/-- Real coordinates give a symmetric complex pairing, including off the diagonal. -/
private theorem real_mode_pair {u v : Mode U} {f g : Space d → ℝ}
    (hu : ∀ᵐ x ∂volume.restrict U, u x = (f x : ℂ))
    (hv : ∀ᵐ x ∂volume.restrict U, v x = (g x : ℂ)) :
    inner ℂ u v = ((∫ x in U, f x * g x : ℝ) : ℂ) := by
  rw [L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  rw [hx, hy, RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul]

private theorem testJet_mass (hU : Domain U) (a b : Test U) :
    inner ℂ (J U (testJet hU a)) (J U (testJet hU b)) =
      ((∫ x in U, a.val x * b.val x : ℝ) : ℂ) :=
  real_mode_pair (f := a.val) (g := b.val) (testJet_jet hU a).value (testJet_jet hU b).value

private theorem testJet_inner_split (hU : Domain U) (a b : Test U) :
    inner ℂ (testJet hU a) (testJet hU b) =
      inner ℂ (J U (testJet hU a)) (J U (testJet hU b)) +
        ((∑ i, ∫ x in U, partialTest a i x * partialTest b i x : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  change _ + (∑ i, inner ℂ (grad (testJet hU a).val i) (grad (testJet hU b).val i)) = _
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    real_mode_pair (testJet_deriv hU a i) (testJet_deriv hU b i))

private theorem testJet_mass_self (hU : Domain U) (a : Test U) :
    inner ℂ (J U (testJet hU a)) (J U (testJet hU a)) = (HeatDomain.mass a.val : ℂ) := by
  rw [testJet_mass, HeatDomain.mass]
  simp only [sq]
  apply congrArg Complex.ofReal
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport a.val from fun h => hx (a.property.2.2 h)), zero_mul]

/-- Each coordinate derivative vanishes off the support of the test. This is
why the restricted graph integral equals the whole-space Dirichlet energy. -/
private theorem partialTest_energy (a : Test U) :
    (∑ i, ∫ x in U, partialTest a i x * partialTest a i x) = HeatDomain.energy a.val := by
  have hi (i : Fin d) : Integrable (fun x => partialTest a i x ^ 2) volume := by
    have hc : Continuous (partialTest a i) :=
      (a.property.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hs : HasCompactSupport (partialTest a i) :=
      a.property.2.1.fderiv_apply ℝ (EuclideanSpace.single i 1)
    exact (hc.memLp_of_hasCompactSupport hs (p := 2) (μ := volume)).integrable_sq
  change _ = ∫ x, ∑ i, partialTest a i x ^ 2
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sq]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hs : tsupport (partialTest a i) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans a.property.2.2
  rw [image_eq_zero_of_notMem_tsupport
    (show x ∉ tsupport (partialTest a i) from fun h => hx (hs h)), zero_mul]

/-- Real polarization suffices because the complex pairing on real jets is symmetric. -/
private theorem inner_of_real_diagonal {A E F : Type*} [Add A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (p : A → E) (q : A → F)
    (hp : ∀ a b, p (a + b) = p a + p b) (hq : ∀ a b, q (a + b) = q a + q b)
    (hs : ∀ a b, inner ℂ (q a) (q b) = inner ℂ (q b) (q a))
    (hd : ∀ a, inner ℂ (q a) (q a) = (inner ℝ (p a) (p a) : ℂ)) (a b : A) :
    inner ℂ (q a) (q b) = (inner ℝ (p a) (p b) : ℂ) := by
  have h := hd (a + b)
  rw [hp, hq] at h
  simp only [inner_add_left, inner_add_right, hd, hs b a, real_inner_comm (p a) (p b),
    Complex.ofReal_add] at h
  linear_combination h / 2

private abbrev dirValue (h : HeatDomain.RegularData U) :=
  DomainH10.toLpRestrict (𝓡 d) h.opens

private theorem testJet_value_inner (hU : Domain U) (h : HeatDomain.RegularData U)
    (a b : Test U) :
    inner ℂ (J U (testJet hU a)) (J U (testJet hU b)) =
      (inner ℝ (dirValue h (HeatDomain.embedTests h a))
        (dirValue h (HeatDomain.embedTests h b)) : ℂ) := by
  refine inner_of_real_diagonal (fun x => dirValue h (HeatDomain.embedTests h x))
    (fun x => J U (testJet hU x)) (by intros; simp only [map_add])
    (by intros; simp only [testJet_add, map_add]) ?_ ?_ a b
  · intro x y
    rw [testJet_mass, testJet_mass]
    simp only [mul_comm]
  · intro x
    rw [testJet_mass_self, HeatDomain.mass_embed h, real_inner_self_eq_norm_sq]

private theorem testJet_inner (hU : Domain U) (h : HeatDomain.RegularData U) (a b : Test U) :
    inner ℂ (testJet hU a) (testJet hU b) =
      (inner ℝ (HeatDomain.embedTests h a) (HeatDomain.embedTests h b) : ℂ) := by
  refine inner_of_real_diagonal (HeatDomain.embedTests h) (testJet hU)
    (map_add _) (testJet_add hU) ?_ ?_ a b
  · intro x y
    rw [testJet_inner_split, testJet_inner_split, testJet_mass, testJet_mass]
    simp only [mul_comm]
  · intro x
    rw [testJet_inner_split, testJet_value_inner hU h, partialTest_energy,
      HeatDomain.energy_embed h, DomainH10.dirichletForm_apply, dirValue,
      DomainH10.inner_toLpRestrict (I := 𝓡 d) (Ω := h.opens), Complex.ofReal_sub]
    abel

private theorem dist_of_real_inner {A E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (p : A → E) (q : A → F)
    (hpq : ∀ a b, inner ℂ (q a) (q b) = (inner ℝ (p a) (p b) : ℂ)) (a b : A) :
    dist (q a) (q b) = dist (p a) (p b) := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq (𝕜 := ℂ), norm_sub_sq_real, ← inner_self_eq_norm_sq (𝕜 := ℂ) (q a),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) (q b), hpq, hpq, hpq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  rfl

/-- The same sequence of tests approximates a weak vector and its graph lift.
The graph is complete since it is closed in the ambient L² product. -/
private theorem testJet_limit (hU : Domain U) (h : HeatDomain.RegularData U)
    (v : DomainH10 (𝓡 d) h.opens) :
    ∃ (u : H U) (a : ℕ → Test U),
      Tendsto (fun n => HeatDomain.embedTests h (a n)) atTop (𝓝 v) ∧
      Tendsto (fun n => testJet hU (a n)) atTop (𝓝 u) := by
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp (HeatDomain.embedTests_dense h v)
  choose a ha using hs
  have hv : Tendsto (fun n => HeatDomain.embedTests h (a n)) atTop (𝓝 v) := by
    simpa only [ha] using hlim
  have hc : CauchySeq (fun n => testJet hU (a n)) := by
    rw [Metric.cauchySeq_iff]
    simp only [dist_of_real_inner _ _ (testJet_inner hU h)]
    exact Metric.cauchySeq_iff.mp hv.cauchySeq
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨u, a, hv, hu⟩

private theorem inner_limit {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {a b : ℕ → E} {c e : ℕ → F} {x y : E} {z w : F}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 z)) (he : Tendsto e atTop (𝓝 w))
    (hp : ∀ n, inner ℂ (c n) (e n) = (inner ℝ (a n) (b n) : ℂ)) :
    inner ℂ z w = (inner ℝ x y : ℂ) := by
  refine tendsto_nhds_unique (hc.inner he) ?_
  simp_rw [hp]
  exact (Complex.continuous_ofReal.tendsto _).comp (ha.inner hb)

/-- The real form domain embeds isometrically in the complex graph. Its graph and
value pairings are the complexifications of the corresponding real pairings.
The approximation also places every image in the closure of compactly supported jets. -/
theorem dirichlet_embedding (h : HeatDomain.RegularData U) :
    ∃ T : DomainH10 (𝓡 d) h.opens → H U,
      Isometry T ∧
      (∀ x y, inner ℂ (T x) (T y) = (inner ℝ x y : ℂ)) ∧
      (∀ x y, inner ℂ (J U (T x)) (J U (T y)) =
        (inner ℝ (DomainH10.toLpRestrict (𝓡 d) h.opens x)
          (DomainH10.toLpRestrict (𝓡 d) h.opens y) : ℂ)) ∧
      ∀ x, T x ∈ closure {z : H U | ∃ g : Space d → ℂ,
        ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧ Jet U g z.val} := by
  have hU : Domain U := ⟨h.isOpen, h.bounded, h.nonempty⟩
  choose T a ha hT using testJet_limit hU h
  have hinner (x y) : inner ℂ (T x) (T y) = (inner ℝ x y : ℂ) :=
    inner_limit (ha x) (ha y) (hT x) (hT y) (fun _ => testJet_inner hU h _ _)
  refine ⟨T, Isometry.of_dist_eq (dist_of_real_inner id T hinner), hinner, ?_, ?_⟩
  · intro x y
    exact inner_limit (((dirValue h).continuous.tendsto x).comp (ha x))
      (((dirValue h).continuous.tendsto y).comp (ha y))
      (((J U).continuous.tendsto (T x)).comp (hT x))
      (((J U).continuous.tendsto (T y)).comp (hT y))
      (fun n => testJet_value_inner hU h (a x n) (a y n))
  · intro x
    exact mem_closure_iff_seq_limit.mpr
      ⟨_, fun n => testJet_core hU (a x n), hT x⟩

/-- The weak spectral basis supplies the modes. Identification matches its eigenvalues
with the variational enumeration, including multiplicities. We take the first
`closedCount U 1` indices, so a mode at the endpoint has zero shifted energy. -/
theorem graph_dirichlet {d : ℕ} (hd : 2 ≤ d) {U : Set (Space d)} (hU : Domain U) :
    ∃ u : Fin (closedCount U 1) → H U,
      Orthonormal ℂ (fun i => J U (u i)) ∧
      (∀ i j, energy (u i) (u j) =
        if i = j then ((1 - HeatDomain.eigenvalue U i.val : ℝ) : ℂ) else 0) ∧
      ∀ i, u i ∈ closure {z : H U | ∃ g : Space d → ℂ,
        ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧ Jet U g z.val} := by
  have h : HeatDomain.RegularData U := ⟨by omega, hU.isOpen, hU.bounded, hU.nonempty⟩
  obtain ⟨b, eig, w, hm, _, _, hj, he, _, _⟩ := HeatDomain.bounded_spectrum h
  have hid (k) := (HeatDomain.identify h b eig w hm hj he k).2
  obtain ⟨T, _, hinner, hvalue, hcore⟩ := dirichlet_embedding h
  -- State the value pairing with the basis measure indexed by U itself.
  have hv (i j : ℕ) : inner ℂ (J U (T (w i))) (J U (T (w j))) =
      (inner ℝ (b i) (b j) : ℂ) := by
    rw [hvalue, hj, hj]
    rfl
  have hform (i j : ℕ) : inner ℝ (w i) (w j) =
      eig i * inner ℝ (b i) (b j) + inner ℝ (b i) (b j) := by
    have hweak := he i (w j)
    rw [DomainH10.dirichletForm_apply,
      ← DomainH10.inner_toLpRestrict (I := 𝓡 d) (Ω := h.opens), hj, hj] at hweak
    exact sub_eq_iff_eq_add.mp hweak
  refine ⟨fun i => T (w i.val), orthonormal_iff_ite.mpr ?_, ?_, fun i => hcore _⟩
  · intro i j
    rw [hv, orthonormal_iff_ite.mp b.orthonormal]
    by_cases hij : i = j <;> simp [Fin.val_inj, hij]
  · intro i j
    rw [energy, hv, hinner, hform, orthonormal_iff_ite.mp b.orthonormal, hid]
    by_cases hij : i = j
    · subst j
      simp
      ring
    · simp [hij, Fin.val_inj]

end Graph
end Gap
