import DeltaRegroup

/-!
# Projection of the six independent blocks

The law of the product coordinates is a product of the individual
two-factor laws. The projection retains the value of the signed equation.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open scoped Classical Topology
namespace JointDelta
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne JointPhysical
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 50000

section Six
variable {X Y Z I J K : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace K]
  (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) (α : Measure I) (β : Measure J) (γ : Measure K)
  [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite α] [SFinite β] [SFinite γ]

theorem six {f : X × Y × Z × I × J × K → ℂ}
    (hf : Integrable f (μ.prod (ν.prod (ρ.prod (α.prod (β.prod γ)))))) :
    (∫ p, f p ∂μ.prod (ν.prod (ρ.prod (α.prod (β.prod γ))))) =
      ∫ x, ∫ y, ∫ z, ∫ i, ∫ j, ∫ k, f (x,y,z,i,j,k) ∂γ ∂β ∂α ∂ρ ∂ν ∂μ := by
  rw [integral_prod f hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with y hy
  rw [integral_prod _ hy]
  apply integral_congr_ae
  filter_upwards [hy.prod_right_ae] with z hz
  rw [integral_prod _ hz]
  apply integral_congr_ae
  filter_upwards [hz.prod_right_ae] with i hi
  exact integral_prod _ hi
end Six

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k l m : ℕ} (q : Data F)
  (x : Labels C k) (y : Labels C l) (z : Labels C m)
  {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  (s : ι₁ ⊕ ι₁ ≃ Option (Fin k)) (t : ι₂ ⊕ ι₂ ≃ Option (Fin l))
  (v : ι₃ ⊕ ι₃ ≃ Option (Fin m))

abbrev Six (F : Type) [Field F] [NumberField F] (k l m : ℕ) :=
  Tail F k × Tail F l × Tail F m × Vec F × Vec F × Vec F

def assemble (p : Six F k l m) : JointPullback.Space (Axis F) k l m :=
  tuple (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1) p.2.2.2.2.2

def sixLaw : Measure (Six F k l m) :=
  (Measure.pi fun j => P.μ (x.tail j)).prod ((Measure.pi fun j => P.μ (y.tail j)).prod
    ((Measure.pi fun j => P.μ (z.tail j)).prod ((P.μ x.head).prod ((P.μ y.head).prod (P.μ z.head)))))

def pairedLaw : Measure (FreePairs.Output F ι₁ ι₂ ι₃) :=
  (groupLaw P x s).prod ((groupLaw P y t).prod (groupLaw P z v))

theorem push :
    MeasurePreserving (fun p : Six F k l m => FreePairs.project F (JointPaired.slots s t v) (assemble p))
      (sixLaw P x y z) (pairedLaw P x y z s t v) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  have hg := ((group_preserving P x s).prod ((group_preserving P y t).prod (group_preserving P z v)))
  have hr := regroup (Measure.pi fun j => P.μ (x.tail j)) (Measure.pi fun j => P.μ (y.tail j))
    (Measure.pi fun j => P.μ (z.tail j)) (P.μ x.head) (P.μ y.head) (P.μ z.head)
  have hd := hg.comp hr
  exact hd

def signed (a : FreePairs.Output F ι₁ ι₂ ι₃) : E F :=
  (coordinates F).symm
    (RealShift.coeff q.H q.s q.a * ∏ i, TileApprox.chart F (a.1 i) +
     RealShift.coeff q.H q.t q.b * ∏ i, TileApprox.chart F (a.2.1 i) +
     RealShift.coeff q.H q.r q.c * ∏ i, TileApprox.chart F (a.2.2 i))

theorem grouped (u : Tail F k) (i : Vec F) :
    (∏ a, TileApprox.chart F (FreePairs.group F (fun a => (s (.inl a),s (.inr a)))
         (pack (u,i)) a)) = (∏ j, TileApprox.chart F (u j)) * TileApprox.chart F i := by
  have h := s.prod_comp (fun j => TileApprox.chart F (pack (u,i) j))
  rw [Fintype.prod_sum_type, Fintype.prod_option, ← prod_mul_distrib] at h
  rw [mul_comm]
  simpa only [FreePairs.group,FreePairs.pair,ContinuousLinearEquiv.apply_symm_apply,pack,
    Option.elim_some,Option.elim_none] using h

theorem project_signed (p : Point F k l m) (u : Vec F) :
    signed q (FreePairs.project F (JointPaired.slots s t v) (tuple p u)) = equation q p u := by
  change (coordinates F).symm
    (RealShift.coeff q.H q.s q.a * (∏ a, TileApprox.chart F
      (FreePairs.group F (fun a => (s (.inl a),s (.inr a))) (pack (p.1,p.2.2.2.1)) a)) +
     RealShift.coeff q.H q.t q.b * (∏ a, TileApprox.chart F
      (FreePairs.group F (fun a => (t (.inl a),t (.inr a))) (pack (p.2.1,p.2.2.2.2)) a)) +
     RealShift.coeff q.H q.r q.c * (∏ a, TileApprox.chart F
      (FreePairs.group F (fun a => (v (.inl a),v (.inr a))) (pack (p.2.2.1,u)) a))) = _
  rw [grouped,grouped,grouped,map_add,map_add]
  simp only [equation,part,third,SliceValue.multiplier,action_apply,mul_assoc]
  rfl

end JointDelta
#print axioms JointDelta.six
#print axioms JointDelta.push
#print axioms JointDelta.project_signed
