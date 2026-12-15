import FiniteANOVALimit
import PairWeakDirect

/-!
# Transport for the actual number-field laws on compact label spaces

Use the original elementary draws at scale H. The coordinate maps are
restricted to the compact supports before applying the continuous lower
estimate. The image law on all finite tuples is unchanged.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open scoped Classical Topology
namespace FiniteANOVA
open GlobalSieve TileScales CellTransport
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

theorem restrict_map {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] {s : ∀ i, Set (X i)}
    (μ : ∀ i, Measure ↥(s i)) [∀ i, IsProbabilityMeasure (μ i)]
    {ν : ∀ i, Measure (X i)} (marg : ∀ i, (μ i).map Subtype.val = ν i)
    {Y : I → Type*} [∀ i, MeasurableSpace (Y i)]
    (T : ∀ i, X i → Y i) (ht : ∀ i, Measurable (T i)) :
    (Measure.pi μ).map (joint fun i => T i ∘ Subtype.val) =
      (Measure.pi ν).map (joint T) := by
  let e := fun (i : I) (z : ↥(s i)) => z.val
  have he : ∀ i, Measurable (e i) := fun _ => measurable_subtype_coe
  have hpi : (Measure.pi μ).map (joint e) = Measure.pi ν := by
    unfold joint
    rw [Measure.pi_map_pi (f := e) (fun i => (he i).aemeasurable)]
    exact congrArg Measure.pi (funext marg)
  rw [← hpi, Measure.map_map (joint_measurable T ht) (joint_measurable e he)]
  rfl

variable {m n : ℕ} {J : Type} [Fintype J]
  {F : Type} [Field F] [NumberField F]
  [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]
  (P : Family (Axis F) (Fin m))
  {S : ℕ → Fin m → Finset (𝓞 F)} {w : ℕ → Fin m → 𝓞 F → ℝ}

/-- A fixed tolerance, valid for every sufficiently large scale of the
actual system and all coordinate projections used in the rank test. -/
theorem direct (μ : ∀ i, Measure ↥(P.Z i)) [∀ i, IsProbabilityMeasure (μ i)]
    (marg : ∀ i, (μ i).map Subtype.val = P.μ i)
    (hs : ∀ i, P.Z i ⊆ (P.μ i).support) (G : ArcLaws.System F P S w)
    (K : (∀ i, ↥(P.Z i)) → Index J m n → Index J m n → ℝ)
    (hK : ∀ i j, Continuous (fun z => K z i j)) {c : ℝ} (hc : 0 < c)
    (lo : Lower μ K c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop,
      ∃ d : ∀ i, ↥(S t i) → ↥(P.Z i),
        (∀ i a, (d i a).val = AmbientTile.scaled (RingOfIntegers.basis F) (height t) a.val) ∧
        Nonempty (Prepared μ K d (fun i a => w t i a.val) ε) := by
  letI : ∀ i, CompactSpace ↥(P.Z i) := fun i => isCompact_iff_compactSpace.mp (P.compact i)
  have hk : Continuous K := continuous_pi fun i => continuous_pi fun j => hK i j
  obtain ⟨B,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  obtain ⟨ε,he,hgap⟩ := choose_error (Fintype.card (Index J m n)) (max 0 B) hc
  refine ⟨ε,he,?_⟩
  obtain ⟨ρ,hρ,hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hk) ε he
  filter_upwards [PairWeak.direct_transport P G hs (half_pos hρ) he,
    G.sieve 0 0 le_rfl le_rfl] with t hT hg
  obtain ⟨T,ht,hdisp,_,hpos,hr⟩ := hT
  let d := fun i (a : ↥(S t i)) =>
    (⟨PairWeak.atPoint S t i a,(hg.1.valid i a.val a.property).2.2⟩ : ↥(P.Z i))
  let U := fun i => T i ∘ (Subtype.val : ↥(P.Z i) → _)
  have heq := restrict_map μ marg T ht
  refine ⟨d, fun i a => rfl, ⟨⟨U,fun i => (ht i).comp measurable_subtype_coe,
    ?_,fun i a => (hg.1.atom i _ a.property).1, ?_, he.le, max 0 B, le_max_left _ _,
    ?_, c, lo, hgap, ?_, ?_⟩⟩⟩
  · unfold U
    rw [heq]
    exact hpos
  · intro i
    simpa only [sum_coe_sort] using hg.1.total i
  · intro z i j
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans
      ((hb z (Set.mem_univ _)).trans (le_max_right _ _)))
  · unfold U
    rw [heq]
    exact hr
  · intro z i j
    let z' := fun k => d k (U k (z k))
    have hzz : dist z z' ≤ ρ/2 := (dist_pi_le_iff (half_pos hρ).le).mpr
      (fun k => by rw [dist_comm]; exact hdisp k (z k).val (z k).property)
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans
      (hmod (lt_of_le_of_lt hzz (half_lt_self hρ))).le)

end FiniteANOVA
#print axioms FiniteANOVA.restrict_map
#print axioms FiniteANOVA.direct
