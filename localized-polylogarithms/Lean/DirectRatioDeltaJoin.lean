import DirectRatioDeltaFinal
import DirectRatioDeltaLimit

/-!
# Iterating two levels of frozen coordinates

Start with a product law already prescribed on S. Keep its draw on T,
where S is a subset of T, and redraw every coordinate outside T. The
result has the original law.
-/
noncomputable section
open Finset Filter NumberField WeightFive.FourierCount GlobalSieve MeasureTheory Metric
open MainData HeadGeometry JointPhysical
open scoped Classical Topology
namespace DirectLabels.Groups
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

section Reshape
variable {X Y Z I J K : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace K]
  (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) (α : Measure I) (β : Measure J) (γ : Measure K)
  [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite α] [SFinite β] [SFinite γ]

private theorem reshape :
    MeasurePreserving (fun p : (X × Y × Z × I × J) × K =>
      (p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2.1,p.1.2.2.2.2,p.2))
      ((μ.prod (ν.prod (ρ.prod (α.prod β)))).prod γ)
      (μ.prod (ν.prod (ρ.prod (α.prod (β.prod γ))))) := by
  have h₁ := measurePreserving_prodAssoc α β γ
  have h₂ := ((MeasurePreserving.id ρ).prod h₁).comp (measurePreserving_prodAssoc ρ (α.prod β) γ)
  have h₃ := ((MeasurePreserving.id ν).prod h₂).comp
    (measurePreserving_prodAssoc ν (ρ.prod (α.prod β)) γ)
  exact ((MeasurePreserving.id μ).prod h₃).comp
    (measurePreserving_prodAssoc μ (ν.prod (ρ.prod (α.prod β))) γ)
end Reshape

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C) (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (S : Finset C) (hST : S ⊆ T) (x : C → Vec F)

include hST in
theorem keep_preserving :
    MeasurePreserving (fun z : (C → Vec F) × (G.FI T → Vec F) => G.put T h z.1 z.2)
      ((frozenLaw S P x).prod (Measure.pi fun i => P.μ (G.remaining T h i)))
      (frozenLaw S P x) := by
  letI hv := frozen_prob S P x
  let μ := fun i => if i ∈ S then Measure.dirac (x i) else P.μ i
  letI hμ (i : C) : IsProbabilityMeasure (μ i) := by
    unfold μ; split
    · infer_instance
    · exact P.prob _
  have he : (fun i => μ (G.remaining T h i)) = (fun i => P.μ (G.remaining T h i)) := by
    funext i
    refine if_neg fun hi => ?_
    have hh := (congrArg (fun U : Finset C => G.remaining T h i ∈ U) (G.omitted T h)).mpr (hST hi)
    exact (mem_sdiff.mp hh).2 (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  rw [← he]
  have hp : MeasurePreserving (fun z : C → Vec F => fun i : ↥T => z i)
      (frozenLaw S P x) (Measure.pi fun i : ↥T => μ i) :=
    by
      have hc := measurePreserving_fst.comp
        (measurePreserving_piEquivPiSubtypeProd (α:=fun _ => Vec F) μ (· ∈ T))
      have hh : (Subtype.fintype (fun i => i ∈ T)) = Finset.Subtype.fintype T := Subsingleton.elim _ _
      rw [hh] at hc
      exact hc
  have hj := measurePreserving_sumPiEquivProdPi_symm
    (X:=fun _ : G.Index T => Vec F) (fun i => μ (G.order T h i))
  have hk := measurePreserving_piCongrLeft (α:=fun _ => Vec F) μ (G.order T h)
  let lawRest := Measure.pi fun i => μ (G.remaining T h i)
  have hm := (hk.comp hj).comp (hp.prod (MeasurePreserving.id lawRest))
  convert hm using 1
  funext z i
  obtain ⟨j,rfl⟩ := (G.order T h).surjective i
  simp only [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  change G.put T h z.1 z.2 (G.index T h j) = _
  unfold put
  rw [paste_at]
  rcases j with j | j | j | j <;> rfl

include hST in
theorem refresh_preserving :
    MeasurePreserving
      (fun z : (G.Param T F) × Vec F => G.paste T h z.1.1 (JointDelta.tuple z.1.2 z.2))
      (((frozenLaw S P x).prod (G.fiveLaw T h P)).prod (P.μ (G.z T h).head))
      (frozenLaw S P x) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  letI hv := frozen_prob S P x
  letI hw := G.five_prob T h P
  let a := G.x T h
  let b := G.y T h
  let c := G.z T h
  have hr := reshape (Measure.pi fun i => P.μ (a.tail i)) (Measure.pi fun i => P.μ (b.tail i))
    (Measure.pi fun i => P.μ (c.tail i)) (P.μ a.head) (P.μ b.head) (P.μ c.head)
  have hp := (G.recombine_preserving T h P).comp hr
  have hq := ((MeasurePreserving.id (frozenLaw S P x)).prod hp).comp
    (measurePreserving_prodAssoc (frozenLaw S P x) (G.fiveLaw T h P) (P.μ c.head))
  exact (G.keep_preserving T h P S hST x).comp hq

end DirectLabels.Groups
#print axioms DirectLabels.Groups.keep_preserving
#print axioms DirectLabels.Groups.refresh_preserving
