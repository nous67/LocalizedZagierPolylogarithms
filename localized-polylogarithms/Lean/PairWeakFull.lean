import PairWeakFamily
import JointRaw

/-!
# Exact supports and Lebesgue null sets for the source laws

The density is zero on the entire boundary. When it is positive on the
interior, a statement holds almost everywhere for the joint law precisely
when it holds almost everywhere for Lebesgue measure on the product of
interiors. A compact support that was specified too generously can also
be replaced by the actual measure support before constructing the laws.
-/
noncomputable section
open Finset Filter MeasureTheory Real NumberField WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairWeak
open GlobalSieve FreePairs
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 190000

section Lebesgue
variable {J C : Type*} [Fintype J] (P : Family J C)

theorem positive_inside (i : C) {x : J → ℝ} (h : 0 < P.ρ i x) : x ∈ interior (P.Z i) := by
  apply interior_maximal _ (isOpen_lt continuous_const (P.lip i).continuous) h
  intro y hy
  by_contra hn
  exact (show 0 < P.ρ i y from hy).ne' (P.off i y hn)

theorem support_subset (i : C) : (P.μ i).support ⊆ P.Z i :=
  Measure.support_subset_of_isClosed (P.compact i).isClosed (GridIntegral.ae_support P i)

def shrink : Family J C :=
  { P with
    Z := fun i => (P.μ i).support
    compact := fun i => (P.compact i).of_isClosed_subset Measure.isClosed_support (support_subset P i)
    bound := fun i y hy => P.bound i y (support_subset P i hy)
    off := fun i y hy => le_antisymm
      (le_of_not_gt fun h => hy (positive_support P i h)) (WeightedDensity.nonneg P i y) }

theorem shrink_full (i : C) : (shrink P).Z i ⊆ ((shrink P).μ i).support := Set.Subset.rfl

variable [Fintype C]

theorem product_density : Measure.pi P.μ =
    volume.withDensity (fun x : C → J → ℝ => ENNReal.ofReal (∏ i, P.ρ i (x i))) := by
  letI := P.prob
  refine Measure.pi_eq fun s hs => ?_
  have hi : Integrable (fun x : C → J → ℝ => ∏ i, P.ρ i (x i)) volume :=
    Integrable.fintype_prod (WeightedDensity.rho_integrable P)
  have hn : ∀ x : C → J → ℝ, 0 ≤ ∏ i, P.ρ i (x i) :=
    fun x => prod_nonneg (fun i _ => WeightedDensity.nonneg P i _)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hn),
    volume_pi,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod P.ρ]
  simp only [← P.density _ _ (hs _)]
  rw [ENNReal.ofReal_prod_of_nonneg (f := fun i => (P.μ i).real (s i)) (fun i _ => ENNReal.toReal_nonneg)]
  exact prod_congr rfl fun i _ => ofReal_measureReal (measure_ne_top (P.μ i) (s i))

theorem ae_interior
    (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x) (q : (C → J → ℝ) → Prop) :
    (∀ᵐ z ∂Measure.pi P.μ, q z) ↔
      ∀ᵐ z ∂volume.restrict (Set.univ.pi (fun i => interior (P.Z i))), q z := by
  have hm : Measurable (fun x : C → J → ℝ => ENNReal.ofReal (∏ i, P.ρ i (x i))) :=
    (univ.measurable_prod (fun i _ =>
      (P.lip i).continuous.measurable.comp (measurable_pi_apply i))).ennreal_ofReal
  rw [product_density,ae_withDensity_iff hm,ae_restrict_iff'
    (MeasurableSet.univ_pi (fun _ => isOpen_interior.measurableSet))]
  have he (x : C → J → ℝ) :
      ENNReal.ofReal (∏ i, P.ρ i (x i)) ≠ 0 ↔ x ∈ Set.univ.pi (fun i => interior (P.Z i)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => WeightedDensity.nonneg P i _),
      prod_ne_zero_iff,Set.mem_univ_pi]
    exact ⟨fun h i => positive_inside P i (ENNReal.ofReal_ne_zero_iff.mp (h i (mem_univ i))),
      fun h i _ => ENNReal.ofReal_ne_zero_iff.mpr (hp i _ (h i))⟩
  simp only [he]

end Lebesgue

section Count
variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C)

theorem source_positive (hs : ∀ j, P.Z j ⊆ (P.μ j).support) (i : C) :
    Measure.IsOpenPosMeasure (source P i) := by
  constructor
  rintro U hU ⟨x,hx⟩
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  have hp := (Measure.mem_support_iff_forall x.val).mp (hs i x.property) V (hV.mem_nhds hx)
  rw [← source_map P i,Measure.map_apply measurable_subtype_coe hV.measurableSet] at hp
  exact hp.ne'

variable [Fintype C] {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem widen_system (hg : ArcLaws.System F (shrink P) S w) : ArcLaws.System F P S w := by
  refine ⟨?_,hg.screen,hg.mix⟩
  intro A B ha hb
  filter_upwards [hg.sieve A B ha hb] with t ht
  refine ⟨⟨?_,ht.1.separate,ht.1.atom,ht.1.total,ht.1.bound⟩,ht.2⟩
  intro i x hx
  obtain ⟨h₁,h₂,h₃⟩ := ht.1.valid i x hx
  exact ⟨h₁,h₂,support_subset P i h₃⟩

omit [Fintype C] in
theorem widen_uniform (hg : JointRaw.Uniform F (shrink P) S w) : JointRaw.Uniform F P S w := by
  intro d r p q hp hq
  filter_upwards [hg d r p q hp hq] with t ht k l m A B D u x y z hab had hbd hu
    hk hl hm he hx hy hz f hf hL
  have hsub : JointPullback.support (shrink P) x y z ⊆ JointPullback.support P x y z :=
    fun _ h => ⟨fun i => support_subset P _ (h.1 i),fun i => support_subset P _ (h.2.1 i),
      fun i => support_subset P _ (h.2.2 i)⟩
  exact ht _ _ _ _ _ _ _ hab had hbd hu hk hl hm he hx hy hz f
    (fun v hv => hf v (hsub hv)) (fun v hv z hz => hL v (hsub hv) z (hsub hz))

theorem supported_laws [Nonempty C]
    (h : ∀ i, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (U : ℕ → C → Finset (𝓞 F)) (a : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P U a ∧ JointRaw.Uniform F P U a ∧
      ArcLaws.System F (shrink P) U a ∧ JointRaw.Uniform F (shrink P) U a := by
  obtain ⟨U,a,hg,ht⟩ := JointRaw.laws F (shrink P)
    (fun i y hy => h i y (support_subset P i hy))
  exact ⟨U,a,widen_system P hg,widen_uniform P ht,hg,ht⟩
end Count

end PairWeak
#print axioms PairWeak.product_density
#print axioms PairWeak.ae_interior
#print axioms PairWeak.source_positive
#print axioms PairWeak.supported_laws
