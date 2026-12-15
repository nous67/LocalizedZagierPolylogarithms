import GoncharovFree

/-!
# Moving the free coordinates in a scaled logarithmic chart

Apply the common radial and angular scaling to every entry of a shift.
This preserves the three vanishing totals and all fixed entries. The
ambient quasi-invariance theorem then acts by ordinary subtraction in
the unit cube. A measurable envelope of the exceptional set permits
the order of the almost-everywhere quantifiers to be reversed.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups SliceTranslate FiniteANOVA
open DirectBox (Coord Vec coordOpen open_coord localChart exp_add)
open scoped Classical Topology
namespace GoncharovBox
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 480

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)} {d : Coeff F}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P d G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    {R : ℝ} {hr : 0 < R}
    (hZ : P.Z = fun _ => box F R hr) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (μ : Measure ↥(SliceShift.shifts G (fixedSet e) (Coord F))) [SFinite μ]

include hZ in
theorem freeLog_cont : Continuous (freeLog R hr (P:=P) (e:=e)) := by
  apply continuous_pi
  intro i
  exact (logs_continuous F R hr).comp_continuous
    (continuous_subtype_val.comp (continuous_apply i))
    (fun z => (congrFun hZ (e i)) ▸ (z i).property)

include hZ in
theorem freeLog_embed : MeasurableEmbedding (freeLog R hr (P:=P) (e:=e)) := by
  letI : ∀ j, CompactSpace ↥(P.Z j) := fun j => isCompact_iff_compactSpace.mp (P.compact j)
  letI : BorelSpace (Fin k → Coord F) := Pi.borelSpace
  apply Topology.IsClosedEmbedding.measurableEmbedding
  apply (freeLog_cont (e:=e) hZ).isClosedEmbedding
  intro x y hxy
  funext i
  apply Subtype.ext
  have hi : logs F R hr (x i).val = logs F R hr (y i).val := congrFun hxy i
  have hm (z : FreeBox P e) : (z i).val ∈ box F R hr := (congrFun hZ (e i)) ▸ (z i).property
  rw [← chart_logs F R hr (hm x),hi,chart_logs F R hr (hm y)]

include hu hf hZ in
theorem fullLog_continuousAt (z : FreeBox P e) :
    ContinuousAt (fullLog R hr P e u) z := by
  have H := (fill_closed P e u hu hf z).continuous
  apply Continuous.continuousAt
  apply continuous_pi
  intro i
  have hmem (y : FreeBox P e) : (fill P e u y) i ∈ box F R hr :=
    (congrFun hZ i) ▸ (u y i).property
  exact (logs_continuous F R hr).comp_continuous ((continuous_apply i).comp H) hmem

def scaleShift (R : ℝ) (hr : 0 < R) (t : SliceShift.shifts G (fixedSet e) (Coord F)) :
    SliceShift.shifts G (fixedSet e) (Coord F) := by
  refine ⟨fun i => scale F R hr (t.val i),?_⟩
  obtain ⟨h,ha,hb,hc⟩ := t.property
  refine ⟨fun i hi => ?_,?_,?_,?_⟩
  · change scale F R hr (t.val i) = 0
    rw [h i hi,map_zero]
  · rw [← map_sum,ha,map_zero]
  · rw [← map_sum,hb,map_zero]
  · rw [← map_sum,hc,map_zero]

theorem subtract_log (b : Coord F) (x : Vec F) (hx : x ∈ box F R hr) :
    subtract (scale F R hr b) x = chart F R hr (logs F R hr x - b) := by
  apply (TileApprox.chart F).injective
  rw [chart_apply,map_sub,sub_eq_add_neg,add_comm,exp_add,← chart_apply,chart_logs F R hr hx]
  exact chart_mult _ _

include hZ in
theorem freeVal_shift (t : SliceShift.shifts G (fixedSet e) (Coord F)) (z : FreeBox P e) :
    linear e (scaleShift R hr t).val (freeVal z) =
      expAll F R hr (freeLog R hr z - t.val ∘ e) := by
  funext i
  exact subtract_log (t.val (e i)) (z i).val
    (show (z i).val ∈ box F R hr from (congrFun hZ (e i)) ▸ (z i).property)

include sol hu hf hZ hp

theorem _root_.FiniteANOVA.Solution.scaled_shift_log
    (t : SliceShift.shifts G (fixedSet e) (Coord F))
    {q : (Fin k → Coord F) → Prop} (hq : ∀ᵐ z ∂ν, q (freeLog R hr z)) :
    ∀ᵐ z ∂ν, freeLog R hr z - t.val ∘ e ∈ coordOpen F (Fin k) →
      q (freeLog R hr z - t.val ∘ e) := by
  have hP' : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0 := by
    rw [hZ]
    exact fun _ => unit F R hr
  have hq' := sol.shift_ambient hu hf hP' (scaleShift R hr t) (q:=q ∘ logAll F R hr) hq
  filter_upwards [hq'] with z hz
  intro hmem
  rw [freeVal_shift hZ] at hz
  have hm := expAll_mem F R hr hmem
  have hn : 0 < freeDensity P e (expAll F R hr (freeLog R hr z - t.val ∘ e)) := by
    apply prod_pos
    intro i _
    apply hp
    rw [hZ]
    exact Set.mem_univ_pi.mp hm i
  simpa only [Function.comp_apply,log_expAll F R hr hmem] using hz hn


theorem _root_.FiniteANOVA.Solution.scaled_shift_fubini {q : (Fin k → Coord F) → Prop} (hq : ∀ᵐ z ∂ν, q (freeLog R hr z)) :
    ∀ᵐ z ∂ν, ∀ᵐ t ∂μ, freeLog R hr z - t.val ∘ e ∈ coordOpen F (Fin k) →
      q (freeLog R hr z - t.val ∘ e) := by
  letI := sol.finite
  letI : BorelSpace (Fin k → Coord F) := Pi.borelSpace
  have hem := freeLog_embed (e:=e) hZ
  have hm : ∀ᵐ x ∂ν.map (freeLog R hr), q x := hem.ae_map_iff.mpr hq
  obtain ⟨s,hs,hsm,hsz⟩ := exists_measurable_superset_of_null (ae_iff.mp hm)
  have hm' : ∀ᵐ x ∂ν.map (freeLog R hr), x ∉ s := by simpa only [ae_iff, not_not] using hsz
  let T := ↥(SliceShift.shifts G (fixedSet e) (Coord F))
  let p : T × FreeBox P e → (Fin k → Coord F) := fun z => freeLog R hr z.2 - z.1.val ∘ e
  have hpc : Continuous p := ((freeLog_cont (e:=e) hZ).comp continuous_snd).sub
    (continuous_pi fun i => (continuous_apply (e i)).comp
      (continuous_subtype_val.comp continuous_fst))
  let K := (coordOpen F (Fin k) ∩ s)ᶜ
  have hk : MeasurableSet (p ⁻¹' K) :=
    hpc.measurable ((open_coord F).measurableSet.inter hsm).compl
  have ht : ∀ᵐ t ∂μ, ∀ᵐ z ∂ν, p (t,z) ∈ K := by
    refine Eventually.of_forall fun t => ?_
    filter_upwards [sol.scaled_shift_log hu hf hZ hp t (hem.ae_map_iff.mp hm')] with z hz
    exact fun h => hz h.1 h.2
  have hh := (Measure.ae_ae_comm (p:=fun t z => p (t,z) ∈ K) hk).mp ht
  filter_upwards [hh] with z hz
  filter_upwards [hz] with t ht'
  intro hmem
  exact by_contra fun hn => ht' ⟨hmem,hs hn⟩

theorem _root_.FiniteANOVA.Solution.scaled_shift_fubini_full {q : (Fin m → Coord F) → Prop}
    (hq : ∀ᵐ z ∂ν, q (fullLog R hr P e u z)) :
    ∀ᵐ z ∂ν, ∀ᵐ t ∂μ, freeLog R hr z - t.val ∘ e ∈ coordOpen F (Fin k) →
      q (fullLog R hr P e u z - t.val) := by
  obtain ⟨x,_⟩ := (show ∀ᵐ _ ∂FreeLaw P e, True from Eventually.of_forall (fun _ => trivial)).exists
  let r : (Fin k → Coord F) → Fin m → Coord F := fun y j =>
    if h : ∃ i, e i = j then y h.choose else fullLog R hr P e u x j
  have hrestore (z : FreeBox P e) (t : SliceShift.shifts G (fixedSet e) (Coord F)) :
      r (freeLog R hr z - t.val ∘ e) = fullLog R hr P e u z - t.val := by
    funext j
    unfold r
    split
    next h =>
      simp only [Pi.sub_apply,Function.comp_apply,fullLog,freeLog,logAll,freeVal,FiniteANOVA.fill]
      conv_rhs => rw [← h.choose_spec,hu]
    next h =>
      have hj : j ∈ fixedSet e := (split_index e j).resolve_right h
      rw [Pi.sub_apply,t.property.1 j hj,sub_zero]
      simp only [fullLog,logAll,FiniteANOVA.fill,hf j hj x z]
  have hq' : ∀ᵐ z ∂ν, (q ∘ r) (freeLog R hr z) := by
    filter_upwards [hq] with z hz
    have hz' := hrestore z 0
    simp only [Submodule.coe_zero,Pi.zero_comp,sub_zero] at hz'
    rwa [Function.comp_apply,hz']
  filter_upwards [sol.scaled_shift_fubini hu hf hZ hp μ hq'] with z hz
  filter_upwards [hz] with t ht
  intro hmem
  rw [← hrestore]
  exact ht hmem

end GoncharovBox
#print axioms FiniteANOVA.Solution.scaled_shift_log
#print axioms FiniteANOVA.Solution.scaled_shift_fubini
#print axioms FiniteANOVA.Solution.scaled_shift_fubini_full
