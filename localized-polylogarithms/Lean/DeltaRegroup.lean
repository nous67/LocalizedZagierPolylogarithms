import JointPaired
import DeltaLimit

/-!
# Regrouping the elementary independent laws

The six independent draws are ordered as in the density argument.
A permutation puts each tail next to its head. After packing each
block, an arbitrary bijection with two copies of the pairing index
assigns each coordinate to its pair, with no overlap.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace JointDelta
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne JointPhysical
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000

section Rearrange
variable {X Y Z I J K : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace K]
  (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) (α : Measure I) (β : Measure J) (γ : Measure K)
  [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite α] [SFinite β] [SFinite γ]

private theorem swap₁₂ :
    MeasurePreserving (fun p : X × Y × Z => (p.2.1,p.1,p.2.2))
      (μ.prod (ν.prod ρ)) (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
      (measurePreserving_prodAssoc μ ν ρ).symm)

theorem regroup :
    MeasurePreserving (fun p : X × Y × Z × I × J × K =>
      ((p.1,p.2.2.2.1),(p.2.1,p.2.2.2.2.1),(p.2.2.1,p.2.2.2.2.2)))
      (μ.prod (ν.prod (ρ.prod (α.prod (β.prod γ)))))
      ((μ.prod α).prod ((ν.prod β).prod (ρ.prod γ))) := by
  have h₁ := (MeasurePreserving.id μ).prod
    ((MeasurePreserving.id ν).prod (swap₁₂ ρ α (β.prod γ)))
  have h₂ := (MeasurePreserving.id μ).prod (swap₁₂ ν α (ρ.prod (β.prod γ)))
  have h₃ := (measurePreserving_prodAssoc μ α (ν.prod (ρ.prod (β.prod γ)))).symm
  have h₄ := (MeasurePreserving.id (μ.prod α)).prod
    ((MeasurePreserving.id ν).prod (swap₁₂ ρ β γ))
  have h₅ := (MeasurePreserving.id (μ.prod α)).prod
    (measurePreserving_prodAssoc ν β (ρ.prod γ)).symm
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

end Rearrange

section Group
variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k : ℕ} (x : Labels C k)
  {ι : Type*} [Fintype ι] (s : ι ⊕ ι ≃ Option (Fin k))

def law (a b : C) := ((P.μ a).prod (P.μ b)).map (Function.uncurry (FreePairs.pair F))

theorem pair_cont (F : Type) [Field F] [NumberField F] :
    Continuous (Function.uncurry (FreePairs.pair F)) := by
  unfold Function.uncurry FreePairs.pair
  fun_prop

theorem prob (a b : C) : IsProbabilityMeasure (law P a b) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  exact Measure.isProbabilityMeasure_map (pair_cont F).measurable.aemeasurable

def groupLaw : Measure (ι → Vec F) :=
  Measure.pi fun i => law P (BlockIntegral.label x.head x.tail (s (.inl i)))
    (BlockIntegral.label x.head x.tail (s (.inr i)))

def pack (p : Tail F k × Vec F) : Option (Fin k) → Vec F := fun j => j.elim p.2 p.1

theorem pack_preserving :
    MeasurePreserving (pack (k:=k))
      ((Measure.pi fun j => P.μ (x.tail j)).prod (P.μ x.head))
      (Measure.pi fun r => P.μ (BlockIntegral.label x.head x.tail r)) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  let e := (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin k) => Vec F)).symm
  have he : pack = ⇑e := by
    funext p r
    cases r <;> rfl
  rw [he]
  exact ⟨e.measurable, Measure.pi_map_piOptionEquivProd (β := fun _ : Option (Fin k) => Vec F)
    (fun r => P.μ (BlockIntegral.label x.head x.tail r))⟩

theorem group_preserving :
    MeasurePreserving (fun p : Tail F k × Vec F =>
        FreePairs.group F (fun i => (s (.inl i),s (.inr i))) (pack p))
      ((Measure.pi fun j => P.μ (x.tail j)).prod (P.μ x.head)) (groupLaw P x s) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  letI hl (a b : C) : IsProbabilityMeasure (law P a b) := prob P a b
  let lab := BlockIntegral.label x.head x.tail
  let μ := fun j => P.μ (lab j)
  have h₁ := (measurePreserving_piCongrLeft (α := fun _ => Vec F) μ s).symm
  have h₂ := measurePreserving_sumPiEquivProdPi (X := fun _ : ι ⊕ ι => Vec F) (fun j => μ (s j))
  have h₃ := (measurePreserving_arrowProdEquivProdArrow (Vec F) (Vec F) ι
    (fun i => μ (s (.inl i))) (fun i => μ (s (.inr i)))).symm
  have h₄ := measurePreserving_pi (α := fun _ : ι => Vec F × Vec F) (β := fun _ => Vec F)
    (fun i => (μ (s (.inl i))).prod (μ (s (.inr i))))
    (fun i => law P (lab (s (.inl i))) (lab (s (.inr i))))
    (f := fun _ => Function.uncurry (FreePairs.pair F))
    (fun _ => ⟨(pair_cont F).measurable,rfl⟩)
  have he : ⇑(MeasurableEquiv.piCongrLeft (fun _ => Vec F) s).symm =
      fun u i => u (s i) := by
    funext u i
    let e := MeasurableEquiv.piCongrLeft (fun _ => Vec F) s
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Vec F) s (e.symm u) i).symm.trans
      (congrFun (e.apply_symm_apply u) (s i))
  rw [he] at h₁
  have ha := h₁.comp (pack_preserving P x)
  have hb := h₂.comp ha
  have hc := h₃.comp hb
  have hd := h₄.comp hc
  exact hd

end Group
end JointDelta
#print axioms JointDelta.regroup
#print axioms JointDelta.prob
#print axioms JointDelta.group_preserving
