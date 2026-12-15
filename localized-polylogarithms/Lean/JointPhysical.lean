import JointPhysicalMain
import JointHeads

/-!
# Agreement of the joint continuous functional with the product main term

Only the first two head variables are integrated freely, under their
original probability laws. The third head is determined by the equation.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical ComplexOrder
namespace JointPhysical
open GlobalSieve MainData CenterFamily HeadGeometry PairedOne
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 250000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : Family (Axis F) C) {k l m : ℕ}


theorem heads (q : Data F) (d : Coeff F) {T T' T'' : Finset C} {L : ℝ}
    (x : Test F P k T L) (y : Test F P l T' L) (z : Test F P m T'' L)
    (f : Tests F k l m)
    (hf : ∀ ξ η ζ, (f (JointCube.encode P.R ξ η ζ) : ℂ) = x.Z ξ * y.Z η * z.Z ζ)
    (u : Tail F k) (v : Tail F l) (w : Tail F m) :
    (∫ i, ∫ j, weight P q d ⟨z.i,z.j⟩ (u,v,w,i,j) *
      (f (inputs P q (u,v,w,i,j)) : ℂ) ∂P.μ y.i ∂P.μ x.i) =
      SliceValue.value q.H q.s q.t q.r q.a q.b q.c x y z u v w * series d := by
  let a := SliceValue.multiplier q.H q.s q.a u
  let b := SliceValue.multiplier q.H q.t q.b v
  let c := SliceValue.multiplier q.H q.r q.c w
  let j := |(action c).det|⁻¹
  let hz := fun i j => HeadTransform.density z w (action (reciprocal c) (-(action a i + action b j)))
  let fx := fun i => x.Z (fun r => r.elim i u)
  let fy := fun i => y.Z (fun r => r.elim i v)
  have ht := JointHeads.pair P x.i y.i fx fy hz
  refine Eq.trans ?_ (congrArg (fun r : ℂ => (j • r) * series d) ht)
  dsimp only
  rw [Complex.real_smul,← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun i => ?_)
  dsimp only
  rw [← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  simp only [inputs, hf, weight, last, hz, fx, fy, j, a, b, c, HeadTransform.density, WeightedDensity.value]
  ring

theorem identity (H : ℝ) {d : Coeff F} {S : C → Finset (𝓞 F)} {X L : ℝ} (e : Choice d S X)
    (x : Test F P k (e.B ∪ e.D) L)
    (y : Test F P l (e.A ∪ e.D) L)
    (z : Test F P m (e.A ∪ e.B) L)
    (f : Tests F k l m)
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0)
    (hH : 0 < H) (hc : freeze d.c e.D e.u ≠ 0)
    (hf : ∀ ξ η ζ, (f (JointCube.encode P.R ξ η ζ) : ℂ) = x.Z ξ * y.Z η * z.Z ζ) :
    main P H d e.A e.B e.D e.u ⟨x.i,x.j⟩ ⟨y.i,y.j⟩ ⟨z.i,z.j⟩ f =
      (PhysicalValue.main H e x y z).re := by
  let q : Data F := ⟨H,e.A.card,e.B.card,e.D.card,freeze d.a e.A e.u,freeze d.b e.B e.u,freeze d.c e.D e.u⟩
  have hv : Valid P q ⟨z.i,z.j⟩ := valid P q _ h hH hc
  unfold main PhysicalValue.main
  rw [functional_apply _ q _ _ _ _ hv]
  apply congrArg Complex.re
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  exact heads P q d x y z f hf u v w

end JointPhysical
#print axioms JointPhysical.heads
#print axioms JointPhysical.identity
