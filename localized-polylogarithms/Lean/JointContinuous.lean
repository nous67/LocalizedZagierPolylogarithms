import JointPhysicalMain
import JointPullback

/-!
# The unencoded physical integral

For a joint function of the free variables, the physical integral evaluates
it at the prescribed solution of the equation for the last head. Off the
third support the integrand vanishes by the density of that head. Only
values on the joint support are used.
-/

noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical ComplexOrder
namespace JointContinuous
open JointPhysical
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {C : Type*}
  (P : Family (Axis F) C) {k l m : ℕ}

def args (q : Data F) (p : Point F k l m) : JointPullback.Space (Axis F) k l m :=
  (fun i => i.elim p.2.2.2.1 p.1,
   fun i => i.elim p.2.2.2.2 p.2.1,
   fun i => i.elim (WithLp.ofLp (last q p)) p.2.2.1)

def value (q : Data F) (d : Coeff F) (x : Labels C k) (y : Labels C l) (z : Labels C m)
    (f : JointPullback.Space (Axis F) k l m → ℝ) : ℝ :=
  (∫ u, ∫ v, ∫ w, ∫ i, ∫ j, weight P q d z (u,v,w,i,j) *
      (f (args q (u,v,w,i,j)) : ℂ)
      ∂P.μ y.head ∂P.μ x.head ∂Measure.pi (fun j => P.μ (z.tail j))
      ∂Measure.pi (fun j => P.μ (y.tail j)) ∂Measure.pi (fun j => P.μ (x.tail j))).re

def raw (H : ℝ) (d : Coeff F) (A B D : Finset C) (u : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m)
    (f : JointPullback.Space (Axis F) k l m → ℝ) : ℝ :=
  value P ⟨H,A.card,B.card,D.card,freeze d.a A u,freeze d.b B u,freeze d.c D u⟩ d x y z f

theorem congr (H : ℝ) (d : Coeff F) (A B D : Finset C) (u u' : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m)
    (f : JointPullback.Space (Axis F) k l m → ℝ)
    (ha : freeze d.a A u = freeze d.a A u')
    (hb : freeze d.b B u = freeze d.b B u')
    (hc : freeze d.c D u = freeze d.c D u') :
    raw P H d A B D u x y z f = raw P H d A B D u' x y z f := by
  unfold raw
  rw [ha,hb,hc]

private theorem pointwise (q : Data F) (d : Coeff F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m)
    (f : JointPullback.Space (Axis F) k l m → ℝ) (g : Tests F k l m)
    (he : ∀ a ∈ JointPullback.support P x y z, g (JointCube.encode P.R a.1 a.2.1 a.2.2) = f a)
    (p : Point F k l m) (hp : p ∈ domain P x y z) :
    weight P q d z p * (g (inputs P q p) : ℂ) = weight P q d z p * (f (args q p) : ℂ) := by
  by_cases h : WithLp.ofLp (last q p) ∈ P.Z z.head
  · have hs : args q p ∈ JointPullback.support P x y z := by
      refine ⟨?_,?_,?_⟩
      · rintro (_|i)
        · exact hp.2.2.2.1
        · exact Set.mem_univ_pi.mp hp.1 i
      · rintro (_|i)
        · exact hp.2.2.2.2
        · exact Set.mem_univ_pi.mp hp.2.1 i
      · rintro (_|i)
        · exact h
        · exact Set.mem_univ_pi.mp hp.2.2.1 i
    rw [show g (inputs P q p) = f (args q p) from he _ hs]
  · simp only [weight,P.off _ _ h,Complex.ofReal_zero,mul_zero,zero_mul]

theorem identity (H : ℝ) (d : Coeff F) (A B D : Finset C) (u : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m)
    (f : JointPullback.Space (Axis F) k l m → ℝ) (g : Tests F k l m)
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0)
    (hH : 0 < H) (hc : freeze d.c D u ≠ 0)
    (he : ∀ a ∈ JointPullback.support P x y z, g (JointCube.encode P.R a.1 a.2.1 a.2.2) = f a) :
    JointPhysical.main P H d A B D u x y z g = raw P H d A B D u x y z f := by
  let q : Data F := ⟨H,A.card,B.card,D.card,freeze d.a A u,freeze d.b B u,freeze d.c D u⟩
  have hv : Valid P q z := valid P q z h hH hc
  unfold JointPhysical.main raw value
  rw [functional_apply _ q _ _ _ _ hv]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [tail_ae P x] with a ha
  apply integral_congr_ae
  filter_upwards [tail_ae P y] with b hb
  apply integral_congr_ae
  filter_upwards [tail_ae P z] with c hcc
  apply integral_congr_ae
  filter_upwards [GridIntegral.ae_support P x.head] with i hi
  apply integral_congr_ae
  filter_upwards [GridIntegral.ae_support P y.head] with j hj
  exact pointwise P q d x y z f g he (a,b,c,i,j) ⟨ha,hb,hcc,hi,hj⟩

end JointContinuous
#print axioms JointContinuous.congr
#print axioms JointContinuous.identity
