import PairedOne
import JointCube

/-!
# Joint tests on the discrete equation

The free tuples use a common alphabet in each tail, so the finite sums
agree with the Fourier count term by term. Invalid occurrences have weight
zero. The resulting real functional is defined on every continuous test of
the three blocks, including tests that couple their coordinates.
-/
noncomputable section
open NumberField Finset WeightFive.FourierCount
open scoped Classical
namespace JointDiscrete
open GlobalSieve MainData CenterFamily GluingScreen PairedOne
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

variable {C : Type*} [Fintype C] {k l m : ℕ} {F : Type} [Field F] [NumberField F]

abbrev Tuple (S : C → Finset (𝓞 F)) (x : Labels C k) :=
  ↥(S x.head) × (Fin k → ↥(sites S))

def coords (S : C → Finset (𝓞 F)) (H : ℝ) (x : Labels C k) (i : Tuple S x) :
    JointCube.Block (Axis F) k :=
  fun r => r.elim (AmbientTile.scaled (RingOfIntegers.basis F) H i.1.val)
    (fun j => AmbientTile.scaled (RingOfIntegers.basis F) H (i.2 j).val)

def mass (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ) (x : Labels C k) (i : Tuple S x) : ℝ :=
  w x.head i.1.val * (∏ j, extend S w (x.tail j) (i.2 j))

omit [NumberField F] in
theorem mass_nonneg (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (hw : ∀ i, ∀ p ∈ S i, 0 < w i p) (x : Labels C k) (i : Tuple S x) :
    0 ≤ mass S w x i := by
  refine mul_nonneg (hw _ _ i.1.property).le (prod_nonneg fun j _ => ?_)
  unfold extend
  split
  · exact (hw _ _ ‹_›).le
  · exact le_rfl

variable (P : Family (Axis F) C)

section Count

variable (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (H : ℝ) (r : ℕ) (d : Coeff F) (A B D : Finset C) (u u' : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m)

def count : C(JointCube.Box (Axis F) k l m, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (H^r)^Fintype.card (Axis F) *
    ∑ i : Tuple S x, ∑ j : Tuple S y, ∑ h : Tuple S z,
      if TorusSum.frequency (block S x) (freeze d.a A u) i +
         TorusSum.frequency (block S y) (freeze d.b B u) j +
         TorusSum.frequency (block S z) (freeze d.c D u) h = 0
      then mass S w x i * mass S w y j * mass S w z h *
        f (JointCube.encode P.R (coords S H x i) (coords S H y j) (coords S H z h))
      else 0
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add, ite_add_zero, sum_add_distrib]
  map_smul' t f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm t]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    split_ifs <;> ring

theorem positive (hH : 0 ≤ H) (hw : ∀ i, ∀ p ∈ S i, 0 < w i p) :
    BernsteinCount.Positive (count P S w H r d A B D u x y z) := by
  intro f hf
  apply mul_nonneg (pow_nonneg (pow_nonneg hH _) _)
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun h _ => ?_
  split_ifs
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mass_nonneg S w hw x i)
      (mass_nonneg S w hw y j)) (mass_nonneg S w hw z h)) (hf _)
  · exact le_rfl

theorem congr
    (ha : freeze d.a A u = freeze d.a A u') (hb : freeze d.b B u = freeze d.b B u')
    (hc : freeze d.c D u = freeze d.c D u') :
    count P S w H r d A B D u x y z = count P S w H r d A B D u' x y z := by
  apply LinearMap.ext
  intro f
  simp only [count,LinearMap.coe_mk,AddHom.coe_mk,ha,hb,hc]

end Count

section Identity
variable {S : C → Finset (𝓞 F)} (w : C → 𝓞 F → ℝ)
    (H : ℝ) (r : ℕ) {d : Coeff F} {Q L : ℝ} {T : Finset C}

theorem coefficient (X : Test F P k T L) (i : Tuple S ⟨X.i, X.j⟩) :
    TorusSum.coefficient (draw S H X) w i =
      (mass S w ⟨X.i,X.j⟩ i : ℂ) * X.Z (coords S H ⟨X.i,X.j⟩ i) := by
  by_cases hv : ∀ j, (i.2 j).val ∈ S (X.j j)
  · simp only [mass,Complex.ofReal_mul,TorusSum.coefficient,draw,BlockIntegral.block,if_pos hv]
    rfl
  · obtain ⟨j,hj⟩ := not_forall.mp hv
    have hz : (∏ j, extend S w (X.j j) (i.2 j)) = 0 :=
      prod_eq_zero (mem_univ j) (if_neg hj)
    simp only [mass,TorusSum.coefficient,draw,BlockIntegral.block,hz,
      Complex.ofReal_zero,mul_zero,zero_mul]

theorem identity (e : Choice d S Q) (X : Test F P k (e.B ∪ e.D) L)
    (Y : Test F P l (e.A ∪ e.D) L) (Z : Test F P m (e.A ∪ e.B) L)
    (f : C(JointCube.Box (Axis F) k l m, ℝ))
    (hf : ∀ ξ η ζ, (f (JointCube.encode P.R ξ η ζ) : ℂ) = X.Z ξ * Y.Z η * Z.Z ζ) :
    count P S w H r d e.A e.B e.D e.u ⟨X.i,X.j⟩ ⟨Y.i,Y.j⟩ ⟨Z.i,Z.j⟩ f =
      (((H^r)^Fintype.card (Axis F)) • EquationReduction.solutions w H e X Y Z).re := by
  suffices eq : (count P S w H r d e.A e.B e.D e.u ⟨X.i,X.j⟩ ⟨Y.i,Y.j⟩ ⟨Z.i,Z.j⟩ f : ℂ)
      = ((H^r)^Fintype.card (Axis F)) • EquationReduction.solutions w H e X Y Z from
    congrArg Complex.re eq
  simp only [count,LinearMap.coe_mk,AddHom.coe_mk,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.real_smul,EquationReduction.solutions]
  apply congrArg (fun b : ℂ => (((H^r)^Fintype.card (Axis F)) : ℝ) * b)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_mul, hf,
    coefficient P w H X, coefficient P w H Y, coefficient P w H Z]
  refine if_congr Iff.rfl ?_ rfl
  ring

end Identity

end JointDiscrete
#print axioms JointDiscrete.mass_nonneg
#print axioms JointDiscrete.positive
#print axioms JointDiscrete.congr
#print axioms JointDiscrete.coefficient
#print axioms JointDiscrete.identity
