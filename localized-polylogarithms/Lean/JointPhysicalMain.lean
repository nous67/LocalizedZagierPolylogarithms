import JointPhysicalKernel
import JointIntegration

/-!
# The positive main-term functional on continuous joint tests
-/

noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical ComplexOrder
namespace JointPhysical
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k l m : ℕ}

abbrev Tests (F : Type) [Field F] [NumberField F] (k l m : ℕ) :=
  C(JointCube.Box (Axis F) k l m,ℝ)

variable (q : Data F) (d : Coeff F) (x : Labels C k) (y : Labels C l) (z : Labels C m)

def functional : Tests F k l m →ₗ[ℝ] ℝ := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  exact if h : Valid P q z then
    JointIntegral.functional (Measure.pi fun j => P.μ (x.tail j)) (Measure.pi fun j => P.μ (y.tail j))
      (Measure.pi fun j => P.μ (z.tail j)) (P.μ x.head) (P.μ y.head)
      (compact P x) (compact P y) (compact P z) (P.compact _) (P.compact _)
      (tail_ae P x) (tail_ae P y) (tail_ae P z) (GridIntegral.ae_support P _) (GridIntegral.ae_support P _)
      (weight_cont P q x y z h d) (inputs_cont P q x y z h)
  else 0

theorem functional_positive : BernsteinCount.Positive (functional P q d x y z) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  unfold functional
  split_ifs with h
  · exact JointIntegral.positive (Measure.pi fun j => P.μ (x.tail j)) (Measure.pi fun j => P.μ (y.tail j))
      (Measure.pi fun j => P.μ (z.tail j)) (P.μ x.head) (P.μ y.head)
      (compact P x) (compact P y) (compact P z) (P.compact _) (P.compact _)
      (tail_ae P x) (tail_ae P y) (tail_ae P z) (GridIntegral.ae_support P _) (GridIntegral.ae_support P _)
      (weight_cont P q x y z h d) (inputs_cont P q x y z h)
      (fun p _ => nonneg P q d z p)
  · exact fun _ _ => le_rfl

theorem functional_apply (h : Valid P q z) (f : Tests F k l m) :
    functional P q d x y z f =
    (∫ u, ∫ v, ∫ w, ∫ i, ∫ j, weight P q d z (u,v,w,i,j) *
      (f (inputs P q (u,v,w,i,j)) : ℂ)
      ∂P.μ y.head ∂P.μ x.head ∂Measure.pi (fun j => P.μ (z.tail j))
      ∂Measure.pi (fun j => P.μ (y.tail j)) ∂Measure.pi (fun j => P.μ (x.tail j))).re := by
  unfold functional
  rw [dif_pos h]
  rfl

/-- The frozen variables enter only through the three coefficients. -/
def main (H : ℝ) (d : Coeff F) (A B D : Finset C) (u : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m) : Tests F k l m →ₗ[ℝ] ℝ :=
  functional P ⟨H,A.card,B.card,D.card,freeze d.a A u,freeze d.b B u,freeze d.c D u⟩ d x y z

theorem positive (H : ℝ) (d : Coeff F) (A B D : Finset C) (u : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m) :
    BernsteinCount.Positive (main P H d A B D u x y z) :=
  functional_positive P _ d x y z

theorem congr (H : ℝ) (d : Coeff F) (A B D : Finset C) (u u' : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m)
    (ha : freeze d.a A u = freeze d.a A u')
    (hb : freeze d.b B u = freeze d.b B u')
    (hc : freeze d.c D u = freeze d.c D u') :
    main P H d A B D u x y z = main P H d A B D u' x y z := by
  unfold main
  rw [ha,hb,hc]

end JointPhysical
#print axioms JointPhysical.functional_positive
#print axioms JointPhysical.functional_apply
#print axioms JointPhysical.positive
#print axioms JointPhysical.congr
