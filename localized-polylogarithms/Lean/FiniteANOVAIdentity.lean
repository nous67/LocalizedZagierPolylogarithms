import FiniteANOVAMarginal

/-!
# Strict positivity from injectivity on the explicit equation measures

Each pair of active supports has a strictly admissible union. Its
unweighted marginal is bounded by compactness and its signed density is
the comparison kernel. Only the vanishing implication remains.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open GlobalSieve MainData DirectLabels DirectLabels.Groups HeadGeometry JointPhysical
open scoped Classical Topology
namespace FiniteANOVA
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 320
set_option maxRecDepth 3200

variable {m n : ℕ} {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J]
  (P : Family (Axis F) (Fin m)) (d : Coeff F) (G : Groups (Fin m) (4*n+2))
  (φ : (Fin m → Vec F) → J → ℝ)

def DirectInjective : Prop :=
  ∀ {k : ℕ} (e : Fin k ↪ Fin m) (he : (fixedSet e).card ≤ n)
    (u : FreeBox P e → Box P), (∀ z i, u z (e i) = z i) →
    (∀ j ∈ fixedSet e, ∀ z y, u z j = u y j) →
    ∀ ν : Measure (FreeBox P e), Solution P d G e (by omega) u ν →
      InjectiveOn (PairWeak.source P) e ν (φ ∘ fill P e u) n

theorem DirectInjective.of_tower
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hc : ∀ j, ContinuousOn (fun z => φ z j) (Set.univ.pi P.Z))
    (hinj : DirectInjective P d G φ) (tw : Tower P d G) :
    PositiveSlices (PairWeak.source P) (kernel P d G φ) := by
  letI : ∀ j, CompactSpace ↥(P.Z j) := fun j => isCompact_iff_compactSpace.mp (P.compact j)
  have hpair (a b) : ContinuousOn (pairTest φ a b) (Set.univ.pi P.Z) := (hc a).mul (hc b)
  suffices h : ContinuousSlices (PairWeak.source P) (kernel P d G φ) by
    intro k e
    exact ContinuousSlices.positive h (kernel_continuous P d G φ hP hpair) e
  intro k e he u hu hf
  have hl : (fixedSet e).card < 4*n+2 := by omega
  obtain ⟨x,_⟩ := (show ∀ᵐ _ ∂FreeLaw P e, True from Eventually.of_forall (fun _ => trivial)).exists
  obtain ⟨ν,sol⟩ := solution P d G e hl u hP hu hf x
  have hfill := (fill_closed P e u hu hf x).continuous
  refine ⟨ν,φ ∘ fill P e u,sol.finite,⟨fun a =>
    (hc a.1).comp_continuous hfill (fill_mem P e u),?_⟩,hinj e he u hu hf ν sol⟩
  intro a b ha _
  let T := a.2.val ∪ b.2.val
  have ht : T.card < 4*n+2 := by unfold T; have := budget a b; omega
  have hs : fixedSet e ⊆ T := fun i hi => mem_union_left _ (ha hi)
  let R := fun z => G.density T ht P d (fun _ => 1) (fill P e u z)
  have hr : Continuous R :=
    (G.density_continuous T ht P d _ hP continuousOn_const).comp_continuous hfill (fill_mem P e u)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuousOn
  refine ⟨C,?_⟩
  intro ψ hψ hdep
  have hp : ∀ i, e i ∉ T → ∀ z t, ψ (Function.update z i t) = ψ z :=
    fun i hi => hdep i (fun h => hi (mem_union_left _ h)) (fun h => hi (mem_union_right _ h))
  have heq := Solution.project P d G e hl u hu hf tw x sol T ht hs
  refine ⟨?_, heq _ (hpair a.1 b.1) ψ hψ hp⟩
  intro hn
  have H := heq (fun _ => 1) continuousOn_const ψ hψ hp
  simp only [one_mul] at H
  rw [H,← integral_const_mul]
  have hi (f : FreeBox P e → ℝ) (h : Continuous f) : Integrable f (FreeLaw P e) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono (hi _ (hr.mul hψ)) (hi _ (continuous_const.mul hψ)) fun z =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (hn z)
  exact (Real.norm_eq_abs _).symm.le.trans (hC z (Set.mem_univ z))

end FiniteANOVA
#print axioms FiniteANOVA.DirectInjective.of_tower
