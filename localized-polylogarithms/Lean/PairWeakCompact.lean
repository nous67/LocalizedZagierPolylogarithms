import PairWeakDirect

/-!
# Transport on the compact supports

Equip the compact subtypes with their actual source probabilities. The
ambient transport restricts to these subtypes without any change of
weights. In particular the distance bound is now pointwise everywhere.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology
namespace PairWeak
open GlobalSieve TileScales FreePairs CellTransport
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C)

def source (i : C) : Measure ↥(P.Z i) := (P.μ i).comap Subtype.val

theorem source_map (i : C) : (source P i).map Subtype.val = P.μ i := by
  rw [source,(MeasurableEmbedding.subtype_coe (P.compact i).measurableSet).map_comap,
    Subtype.range_coe,Measure.restrict_eq_self_of_ae_mem (GridIntegral.ae_support P i)]

instance source_prob (i : C) : IsProbabilityMeasure (source P i) := by
  haveI : IsProbabilityMeasure ((source P i).map Subtype.val) := by
    rw [source_map]; exact P.prob i
  exact Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable

instance source_atomless (i : C) : NoAtoms (source P i) := by
  letI := atomless P i
  constructor
  intro x
  rw [source,(MeasurableEmbedding.subtype_coe (P.compact i).measurableSet).comap_apply,
    Set.image_singleton,measure_singleton]

variable [Fintype C] [DecidableEq C] [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]
  {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

omit [DecidableEq C] [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)] in
theorem source_pi :
    (Measure.pi (source P)).map (joint fun i => (Subtype.val : ↥(P.Z i) → Vec F)) =
      Measure.pi P.μ := by
  letI := P.prob
  have hfin : ∀ i, SigmaFinite ((source P i).map Subtype.val) :=
    fun i => by rw [source_map]; infer_instance
  unfold joint
  rw [Measure.pi_map_pi (μ := source P) (hμ := hfin) (f := fun i => (Subtype.val : ↥(P.Z i) → Vec F))
    (fun _ => measurable_subtype_coe.aemeasurable)]
  simp only [source_map]

theorem compact_transport (G : ArcLaws.System F P S w)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support) {ρ ε : ℝ} (hp : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ (d : ∀ i, ↥(S t i) → ↥(P.Z i)) (U : ∀ i, ↥(P.Z i) → ↥(S t i)),
      (∀ i a, (d i a).val = scale (height t) a.val) ∧
      (∀ i, Measurable (U i)) ∧
      (∀ i z, dist (d i (U i z)) z ≤ ρ) ∧
      (∀ y, 0 < ((Measure.pi (source P)).map (joint U)).real {y}) ∧
      (∀ i (a : ↥(S t i)), 0 < w t i a.val) ∧
      (∀ i, ∑ a : ↥(S t i), w t i a.val = 1) ∧
      ∀ (s : Finset C) (y : ∀ i, ↥(S t i)),
        |(∏ i ∈ s, w t i (y i).val) /
          ((Measure.pi (source P)).map (joint U)).real (cylinder s y) - 1| ≤ ε := by
  filter_upwards [direct_transport P G hs hp he,G.sieve 0 0 le_rfl le_rfl] with t ht hg
  obtain ⟨T,hT,hd,hm,hpos,hrat⟩ := ht
  let d := fun i (a : ↥(S t i)) => (⟨atPoint S t i a,(hg.1.valid i _ a.property).2.2⟩ : ↥(P.Z i))
  let U := fun i => T i ∘ (Subtype.val : ↥(P.Z i) → Vec F)
  have hmap : (Measure.pi (source P)).map (joint U) = (Measure.pi P.μ).map (joint T) := by
    rw [← source_pi P, Measure.map_map hm (joint_measurable _ fun _ => measurable_subtype_coe)]
    rfl
  refine ⟨d,U,fun _ _ => rfl,fun i => (hT i).comp measurable_subtype_coe,
    fun i z => hd i z.val z.property,?_,fun i a => (hg.1.atom i _ a.property).1,?_,?_⟩
  · rw [hmap]; exact hpos
  · intro i
    rw [sum_coe_sort,hg.1.total]
  · rw [hmap]; exact hrat

end PairWeak
#print axioms PairWeak.source_map
#print axioms PairWeak.source_pi
#print axioms PairWeak.compact_transport
