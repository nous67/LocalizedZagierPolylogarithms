import SliceTranslateSolution

/-!
# Interchanging the allowed shifts and the equation measure

No measurability of the predicate is needed. The exception on the
initial slice is covered by a Borel null set in logarithmic coordinates.
Shift this Borel set, use Fubini, and then recover the original predicate.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceTranslate
open scoped Classical Topology
namespace FiniteANOVA
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 420

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)} {d : Coeff F}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P d G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (μ : Measure ↥(SliceShift.shifts G (fixedSet e) (Coord F))) [SFinite μ]

def fullLog (P : Family (Axis F) (Fin m)) (e : Fin k ↪ Fin m)
    (u : FreeBox P e → ∀ i, ↥(P.Z i)) (z : FreeBox P e) := logAll F (fill P e u z)

include hZ in
theorem freeLog_cont : Continuous (freeLog (P:=P) (e:=e)) := by
  apply continuous_pi
  intro i
  exact (logs_continuous F).comp_continuous
    (continuous_subtype_val.comp (continuous_apply i))
    (fun z => (congrFun hZ (e i)) ▸ (z i).property)

include hZ in
theorem freeLog_embed : MeasurableEmbedding (freeLog (P:=P) (e:=e)) := by
  letI : ∀ j, CompactSpace ↥(P.Z j) := fun j => isCompact_iff_compactSpace.mp (P.compact j)
  letI : BorelSpace (Fin k → Coord F) := Pi.borelSpace
  apply Topology.IsClosedEmbedding.measurableEmbedding
  apply (freeLog_cont (e:=e) hZ).isClosedEmbedding
  intro x y hxy
  funext i
  apply Subtype.ext
  have hi : logs F (x i).val = logs F (y i).val := congrFun hxy i
  have hm (z : FreeBox P e) : (z i).val ∈ box F := (congrFun hZ (e i)) ▸ (z i).property
  rw [← chart_logs F (hm x),hi,chart_logs F (hm y)]

include sol hu hf hZ hp

theorem Solution.shift_fubini {q : (Fin k → Coord F) → Prop} (hq : ∀ᵐ z ∂ν, q (freeLog z)) :
    ∀ᵐ z ∂ν, ∀ᵐ t ∂μ, freeLog z - t.val ∘ e ∈ coordOpen F (Fin k) →
      q (freeLog z - t.val ∘ e) := by
  letI := sol.finite
  letI : BorelSpace (Fin k → Coord F) := Pi.borelSpace
  have hem := freeLog_embed (e:=e) hZ
  have hm : ∀ᵐ x ∂ν.map freeLog, q x := hem.ae_map_iff.mpr hq
  obtain ⟨s,hs,hsm,hsz⟩ := exists_measurable_superset_of_null (ae_iff.mp hm)
  have hm' : ∀ᵐ x ∂ν.map freeLog, x ∉ s := by simpa only [ae_iff, not_not] using hsz
  let T := ↥(SliceShift.shifts G (fixedSet e) (Coord F))
  let p : T × FreeBox P e → (Fin k → Coord F) := fun z => freeLog z.2 - z.1.val ∘ e
  have hpc : Continuous p := ((freeLog_cont (e:=e) hZ).comp continuous_snd).sub
    (continuous_pi fun i => (continuous_apply (e i)).comp
      (continuous_subtype_val.comp continuous_fst))
  let K := (coordOpen F (Fin k) ∩ s)ᶜ
  have hk : MeasurableSet (p ⁻¹' K) :=
    hpc.measurable ((open_coord F).measurableSet.inter hsm).compl
  have ht : ∀ᵐ t ∂μ, ∀ᵐ z ∂ν, p (t,z) ∈ K := by
    refine Eventually.of_forall fun t => ?_
    filter_upwards [sol.shift_log hu hf hZ hp t (hem.ae_map_iff.mp hm')] with z hz
    exact fun h => hz h.1 h.2
  have hh := (Measure.ae_ae_comm (p:=fun t z => p (t,z) ∈ K) hk).mp ht
  filter_upwards [hh] with z hz
  filter_upwards [hz] with t ht'
  intro hmem
  exact by_contra fun hn => ht' ⟨hmem,hs hn⟩

theorem Solution.shift_fubini_full {q : (Fin m → Coord F) → Prop}
    (hq : ∀ᵐ z ∂ν, q (fullLog P e u z)) :
    ∀ᵐ z ∂ν, ∀ᵐ t ∂μ, freeLog z - t.val ∘ e ∈ coordOpen F (Fin k) →
      q (fullLog P e u z - t.val) := by
  obtain ⟨x,_⟩ := (show ∀ᵐ _ ∂FreeLaw P e, True from Eventually.of_forall (fun _ => trivial)).exists
  let r : (Fin k → Coord F) → Fin m → Coord F := fun y j =>
    if h : ∃ i, e i = j then y h.choose else fullLog P e u x j
  have hr (z : FreeBox P e) (t : SliceShift.shifts G (fixedSet e) (Coord F)) :
      r (freeLog z - t.val ∘ e) = fullLog P e u z - t.val := by
    funext j
    unfold r
    split
    next h =>
      simp only [Pi.sub_apply,Function.comp_apply,fullLog,freeLog,logAll,freeVal,fill]
      conv_rhs => rw [← h.choose_spec,hu]
    next h =>
      have hj : j ∈ fixedSet e := (split_index e j).resolve_right h
      rw [Pi.sub_apply,t.property.1 j hj,sub_zero]
      simp only [fullLog,logAll,fill,hf j hj x z]
  have hq' : ∀ᵐ z ∂ν, (q ∘ r) (freeLog z) := by
    filter_upwards [hq] with z hz
    have hz' := hr z 0
    simp only [Submodule.coe_zero,Pi.zero_comp,sub_zero] at hz'
    rwa [Function.comp_apply,hz']
  filter_upwards [sol.shift_fubini hu hf hZ hp μ hq'] with z hz
  filter_upwards [hz] with t ht
  intro hmem
  rw [← hr]
  exact ht hmem

end FiniteANOVA
#print axioms FiniteANOVA.Solution.shift_fubini
#print axioms FiniteANOVA.Solution.shift_fubini_full
