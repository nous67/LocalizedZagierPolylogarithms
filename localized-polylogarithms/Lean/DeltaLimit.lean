import JointDeltaAverage
import JointDeltaSupport

/-!
# The physical main term as a small-ball limit

The normalized six-fold expectation is taken before eliminating any
variable. There is no smoothness or boundedness requirement off the
compact support, and no choice of the value of a density on a null set.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical Topology
namespace JointDelta
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne JointPhysical
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k l m : ℕ} (q : Data F) (d : Coeff F)
  (x : Labels C k) (y : Labels C l) (z : Labels C m)
  (f : JointPullback.Space (Axis F) k l m → ℝ)

def equation (p : Point F k l m) (t : Vec F) : E F :=
  part q p + action (third q p.2.2.1) (WithLp.toLp 2 t)

def test (r : ℝ) (p : Point F k l m) (t : Vec F) : ℂ :=
  if equation q p t ∈ ball 0 r then series d * (f (tuple p t) : ℂ) else 0

def average (r : ℝ) : ℝ :=
  ((volume.real (ball (0:E F) r))⁻¹ •
    (∫ u, ∫ v, ∫ w, ∫ i, ∫ j, ∫ t, test q d f r (u,v,w,i,j) t
      ∂P.μ z.head ∂P.μ y.head ∂P.μ x.head ∂Measure.pi (fun j => P.μ (z.tail j))
      ∂Measure.pi (fun j => P.μ (y.tail j)) ∂Measure.pi (fun j => P.μ (x.tail j)))).re

theorem head (h : Valid P q z) (r : ℝ) (p : Point F k l m)
    (hp : p.2.2.1 ∈ support P z) :
    (∫ t, test q d f r p t ∂P.μ z.head) =
      ∫ v in ball (0:E F) r, density P q d z f v p :=
  affine P z.head (third q p.2.2.1) (h _ hp) (part q p)
    (fun t => series d * (f (tuple p t) : ℂ)) _ measurableSet_ball

theorem smallBall (h : Valid P q z) (hf : ContinuousOn f (JointPullback.support P x y z)) :
    Tendsto (average P q d x y z f) (𝓝[>] (0:ℝ)) (𝓝 (JointContinuous.value P q d x y z f)) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  have hl := JointDeltaAverage.limit (Measure.pi fun j => P.μ (x.tail j))
    (Measure.pi fun j => P.μ (y.tail j)) (Measure.pi fun j => P.μ (z.tail j))
    (P.μ x.head) (P.μ y.head)
    (compact P x) (compact P y) (compact P z) (P.compact _) (P.compact _)
    (tail_ae P x) (tail_ae P y) (tail_ae P z) (GridIntegral.ae_support P _) (GridIntegral.ae_support P _)
    (density P q d z f) (density_cont_on P q d x y z f h hf)
  simp only [density_zero, integral_smul] at hl
  refine (Complex.continuous_re.continuousAt.tendsto.comp hl).congr' (Eventually.of_forall ?_)
  intro r
  unfold average
  simp only [Function.comp_apply]
  apply congrArg Complex.re
  apply congrArg (_ • ·)
  apply integral_congr_ae
  filter_upwards with u
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards [tail_ae P z] with w hw
  apply integral_congr_ae
  filter_upwards with i
  apply integral_congr_ae
  filter_upwards with j
  exact (head P q d z f h r (u,v,w,i,j) hw).symm

end JointDelta
#print axioms JointDelta.head
#print axioms JointDelta.smallBall
