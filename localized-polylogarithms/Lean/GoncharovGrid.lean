import DirectRestriction

/-!
# A common arithmetic grid for finitely many restriction estimates

The sampling sequence depends only on the continuous boxes and their laws.
The support budget, grouping, coefficients and finite test alphabet may all
vary with the index. The threshold in the eventual conclusion may depend on
the chosen finite family.
-/
noncomputable section
open NumberField WeightFive.FourierCount MeasureTheory Filter
open GlobalSieve MainData TileScales FiniteANOVA PairWeak
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 270000

universe u
variable {m : ℕ} {F : Type} [Field F] [NumberField F]
    [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]
    (P : Family (Axis F) (Fin m))

/-- Transfer positivity on any preassigned sampling sequence satisfying
the system and counting estimates for this particular equation. -/
theorem ready_of_estimates {N : ℕ} {J : Type} [Fintype J]
    (d : Coeff F) (G : Groups (Fin m) (4*N+2))
    (φ : (Fin m → Axis F → ℝ) → J → ℝ)
    (hP : ∀ i, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
    {S : ℕ → Fin m → Finset (𝓞 F)} {w : ℕ → Fin m → 𝓞 F → ℝ}
    (hg : ArcLaws.System F P S w)
    (hest : ∀ᶠ t in atTop, Good P (S t) (w t) d t 1 1 (4*N+2))
    (hf : Regular P φ) (hp : Positive P d G φ) :
    ∀ᶠ t in atTop, Ready P d G φ (S t) t := by
  have hc := kernel_continuous P d G φ hP (hf.continuous P φ)
  obtain ⟨γ,hγ,hl⟩ := positive_lower P d G φ hc hp
  obtain ⟨ε,he,hu⟩ := FiniteANOVA.direct P (source P) (source_map P) hs hg
    (kernel P d G φ) hc hγ hl
  have hlim : Tendsto (fun t : ℕ => Real.exp (-(1:ℝ)*t)) atTop (𝓝 0) := by
    simp only [neg_one_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [hest, hu, hf.eventually P φ, hlim.eventually (ge_mem_nhds he)]
    with t ht hu' hf' hε X pr tests hr
  obtain ⟨emb,heq,⟨prep⟩⟩ := hu'
  exact comparison P (S t) (w t) d G t φ (source P) _ emb pr tests ht hf' hε prep
    (reference_target P (S t) d G t φ) (target_kernel P (S t) d G t φ emb heq) hr

variable [Nonempty (Fin m)]

/-- Choose the sampling sequence before specifying any finite subfamily.
The ambient index type need not itself be finite. -/
theorem universal_grid
    (hP : ∀ i, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support) :
    ∃ (S : ℕ → Fin m → Finset (𝓞 F)) (w : ℕ → Fin m → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧
      ∀ {K : Type u} {J : K → Type} [∀ k, Fintype (J k)] {N : K → ℕ}
        (d : K → Coeff F) (G : ∀ k, Groups (Fin m) (4*N k+2))
        (φ : ∀ k, (Fin m → Axis F → ℝ) → J k → ℝ)
        (I : Set K), I.Finite →
        (∀ k ∈ I, Regular P (φ k)) → (∀ k ∈ I, Positive P (d k) (G k) (φ k)) →
        ∀ᶠ t in atTop, ∀ k ∈ I, Ready P (d k) (G k) (φ k) (S t) t := by
  obtain ⟨S,w,hg,hest⟩ := laws P hP
  refine ⟨S,w,hg,?_⟩
  intro K J _ N d G φ I hI hf hp
  refine (eventually_all_finite hI).mpr fun k hk => ?_
  exact ready_of_estimates P (d k) (G k) (φ k) hP hs hg
    (hest (d k) (4*N k+2) 1 1 zero_le_one zero_le_one) (hf k hk) (hp k hk)

/-- All members of a finite system admit restriction comparisons at every
sufficiently large common height, with the same grid and sampling weights. -/
theorem grid_family {K : Type u} [Finite K] {J : K → Type} [∀ k, Fintype (J k)]
    {N : K → ℕ} (d : K → Coeff F) (G : ∀ k, Groups (Fin m) (4*N k+2))
    (φ : ∀ k, (Fin m → Axis F → ℝ) → J k → ℝ)
    (hP : ∀ i, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
    (hf : ∀ k, Regular P (φ k)) (hp : ∀ k, Positive P (d k) (G k) (φ k)) :
    ∃ (S : ℕ → Fin m → Finset (𝓞 F)) (w : ℕ → Fin m → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧
      ∀ᶠ t in atTop, ∀ k, Ready P (d k) (G k) (φ k) (S t) t := by
  obtain ⟨S,w,hg,h⟩ := universal_grid.{u} P hP hs
  refine ⟨S,w,hg,?_⟩
  filter_upwards [h d G φ Set.univ (Set.finite_univ)
    (fun k _ => hf k) (fun k _ => hp k)] with t ht k
  exact ht k (Set.mem_univ k)

end DirectLabels.Groups
#print axioms DirectLabels.Groups.ready_of_estimates
#print axioms DirectLabels.Groups.universal_grid
#print axioms DirectLabels.Groups.grid_family
