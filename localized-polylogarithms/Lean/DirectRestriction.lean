import DirectKernel

/-!
# The finite restriction comparison from strict positivity on the continuous boxes

For any fixed alphabet of bounded Lipschitz observables, the numerical
gap, perturbation tolerance, transport and discrete counting estimates
are all derived internally. The output comparison is suitable for
PeriodCriterion.determinant after choosing the period tests.
-/
noncomputable section
open Finset NumberField WeightFive.FourierCount MeasureTheory Filter
open GlobalSieve MainData TileScales FiniteANOVA PairWeak
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 270000
variable {m N : ℕ} {J : Type} [Fintype J]
   {F : Type} [Field F] [NumberField F] (P : Family (Axis F) (Fin m))
   (d : Coeff F) (G : Groups (Fin m) (4*N+2))
   (φ : (Fin m → Axis F → ℝ) → J → ℝ)

def Regular : Prop := ∀ i j, ∃ L, Test P (pairTest φ i j) L

omit [Fintype J] in
theorem Regular.continuous (h : Regular P φ) (i j : J) :
    ContinuousOn (pairTest φ i j) (Set.univ.pi P.Z) := by
  obtain ⟨L,_,hl⟩ := h i j
  have hb : LipschitzOnWith L.toNNReal (pairTest φ i j) (Set.univ.pi P.Z) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq]
    exact (hl x (Set.mem_univ_pi.mp hx) y (Set.mem_univ_pi.mp hy)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  exact hb.continuousOn

theorem Regular.eventually (h : Regular P φ) :
    ∀ᶠ t : ℕ in atTop, ∀ i j, Test P (pairTest φ i j) (Real.exp (1*t)) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  obtain ⟨L,hm,hl⟩ := h i j
  have ht : Tendsto (fun t : ℕ => Real.exp (1*(t:ℝ))) atTop atTop := by
    simp only [one_mul]
    exact Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop L)] with t ht'
  exact ⟨fun x hx => (hm x hx).trans ht',fun x hx y hy =>
    (hl x hx y hy).trans (mul_le_mul_of_nonneg_right ht' dist_nonneg)⟩

variable [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]

def Ready (S : Fin m → Finset (𝓞 F)) (t : ℕ) : Prop :=
  ∀ {X : Type} (pr : X → Row S) (tests : X → J → ℝ), Realizes S d G t φ pr tests →
    Nonempty (MarginalCriterion.Comparison (SymbolRows.small (fun i => ↥(S i)) N)
      pr tests (Supports (Fin m) N) (Code S) (Measure.pi (source P)))

theorem from_positive [Nonempty (Fin m)]
    (hP : ∀ i, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
    (hf : Regular P φ) (hp : Positive P d G φ) :
    ∃ (S : ℕ → Fin m → Finset (𝓞 F)) (w : ℕ → Fin m → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧ ∀ᶠ t in atTop, Ready P d G φ (S t) t := by
  obtain ⟨S,w,hg,hest⟩ := laws P hP
  have hc := kernel_continuous P d G φ hP (hf.continuous P φ)
  obtain ⟨γ,hγ,hl⟩ := positive_lower P d G φ hc hp
  obtain ⟨ε,he,hu⟩ := FiniteANOVA.direct P (source P) (source_map P) hs hg
    (kernel P d G φ) hc hγ hl
  have hlim : Tendsto (fun t : ℕ => Real.exp (-(1:ℝ)*t)) atTop (𝓝 0) := by
    simp only [neg_one_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨S,w,hg,?_⟩
  filter_upwards [hest d (4*N+2) 1 1 zero_le_one zero_le_one, hu,
    hf.eventually P φ, hlim.eventually (ge_mem_nhds he)] with t ht hu' hf' hε X pr tests hr
  obtain ⟨emb,heq,⟨prep⟩⟩ := hu'
  exact comparison P (S t) (w t) d G t φ (source P) _ emb pr tests ht hf' hε prep
    (reference_target P (S t) d G t φ) (target_kernel P (S t) d G t φ emb heq) hr

end DirectLabels.Groups
#print axioms DirectLabels.Groups.Regular.continuous
#print axioms DirectLabels.Groups.from_positive
