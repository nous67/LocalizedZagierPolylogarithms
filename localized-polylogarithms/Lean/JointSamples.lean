import JointPullback
import JointDiscrete

/-!
# Product sampling on the labelled supports

Each free occurrence uses its own support. Even if two occurrences have
the same label, their draws are independent. The test on integral-basis
coordinates may be arbitrary off the product of the continuous supports.
-/
noncomputable section
open NumberField Finset WeightFive.FourierCount
open scoped Classical
namespace JointSamples
open MainData CenterFamily GlobalSieve GluingScreen PairedOne JointDiscrete
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C] {k l m : ℕ}

abbrev Sample (S : C → Finset (𝓞 F)) (x : Labels C k) :=
  ∀ i, ↥(S (BlockIntegral.label x.head x.tail i))

abbrev Lists (F : Type) [Field F] [NumberField F] (k l m : ℕ) :=
  JointPullback.Space (Axis F) k l m

variable (P : Family (Axis F) C) (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (H : ℝ) (r : ℕ) (d : Coeff F) (A B D : Finset C) (u u' : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m)

def vector (p : Sample S x) : JointCube.Block (Axis F) k :=
  fun t => AmbientTile.scaled (RingOfIntegers.basis F) H (p t).val

def weight (p : Sample S x) :=
  ∏ t, w (BlockIntegral.label x.head x.tail t) (p t).val

def value (p : Sample S x) := ∏ t, (p t).val

/-- The scaled weighted sum of the raw joint test over the exact equation. -/
def raw (_P : Family (Axis F) C) (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (H : ℝ) (r : ℕ) (d : Coeff F) (A B D : Finset C) (u : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m) (f : Lists F k l m → ℝ) : ℝ :=
  (H^r)^Fintype.card (Axis F) * ∑ i : Sample S x, ∑ j : Sample S y, ∑ h : Sample S z,
    if freeze d.a A u * value S x i + freeze d.b B u * value S y j +
       freeze d.c D u * value S z h = 0
    then weight S w x i * weight S w y j * weight S w z h *
      f (vector S H x i, vector S H y j, vector S H z h)
    else 0

omit [Fintype C] in
theorem congr (f : Lists F k l m → ℝ)
    (ha : freeze d.a A u = freeze d.a A u') (hb : freeze d.b B u = freeze d.b B u')
    (hc : freeze d.c D u = freeze d.c D u') :
    raw P S w H r d A B D u x y z f = raw P S w H r d A B D u' x y z f := by
  simp only [raw,ha,hb,hc]

def embed (p : Sample S x) : Tuple S x :=
  (p none,fun j => ⟨(p (some j)).val,
    mem_biUnion.mpr ⟨x.tail j,mem_univ _,(p (some j)).property⟩⟩)

omit [NumberField F] in
theorem embed_injective : Function.Injective (embed S x) := by
  intro p q e
  funext i
  cases i with
  | none => exact congrArg Prod.fst e
  | some j => exact Subtype.ext (congrArg (fun t => (t.2 j).val) e)

omit [NumberField F] in
theorem restrict (φ : Tuple S x → ℝ) (hz : ∀ i, mass S w x i = 0 → φ i = 0) :
    ∑ i, φ i = ∑ p, φ (embed S x p) := by
  symm
  refine Fintype.sum_of_injective _ (embed_injective S x) _ φ ?_ (fun _ => rfl)
  intro i hi
  apply hz
  by_cases hs : ∀ j, (i.2 j).val ∈ S (x.tail j)
  · exfalso
    apply hi
    refine ⟨fun t => Option.casesOn
      (motive := fun t => ↥(S (BlockIntegral.label x.head x.tail t))) t
      i.1 (fun j => ⟨(i.2 j).val,hs j⟩),?_⟩
    exact Prod.ext rfl (funext fun _ => Subtype.ext rfl)
  · obtain ⟨j,hj⟩ := not_forall.mp hs
    have hm : (∏ j, extend S w (x.tail j) (i.2 j)) = 0 :=
      prod_eq_zero (mem_univ j) (if_neg hj)
    rw [mass,hm,mul_zero]

omit [NumberField F] in
theorem mass_embed (i : Sample S x) : mass S w x (embed S x i) = weight S w x i := by
  rw [mass,weight,Fintype.prod_option]
  congr 1
  exact prod_congr rfl (fun j _ => if_pos (i (some j)).property)

theorem coords_embed (i : Sample S x) : coords S H x (embed S x i) = vector S H x i := by
  funext j
  cases j <;> rfl

omit [NumberField F] in
theorem freq_embed (a : 𝓞 F) (i : Sample S x) :
    TorusSum.frequency (block S x) a (embed S x i) = a * value S x i := by
  rw [value,Fintype.prod_option]
  rfl

theorem sum_formula (g : C(JointCube.Box (Axis F) k l m,ℝ)) :
    JointDiscrete.count P S w H r d A B D u x y z g =
      raw P S w H r d A B D u x y z
        (fun q => g (JointCube.encode P.R q.1 q.2.1 q.2.2)) := by
  simp only [JointDiscrete.count,LinearMap.coe_mk,AddHom.coe_mk,raw]
  congr 1
  refine (restrict S w x _ ?_).trans ?_
  · intro i hi
    simp only [hi, zero_mul, ite_self, sum_const_zero]
  refine sum_congr rfl fun i _ => (restrict S w y _ ?_).trans ?_
  · intro j hj
    simp only [hj, mul_zero, zero_mul, ite_self, sum_const_zero]
  refine sum_congr rfl fun j _ => (restrict S w z _ ?_).trans ?_
  · intro h hh
    simp only [hh, mul_zero, zero_mul, ite_self]
  exact sum_congr rfl (fun h _ => by
    simp only [mass_embed,coords_embed,freq_embed])

omit [Fintype C] in
theorem mem_support
    (hS : ∀ i, ∀ a ∈ S i, AmbientTile.scaled (RingOfIntegers.basis F) H a ∈ P.Z i)
    (i : Sample S x) (j : Sample S y) (h : Sample S z) :
    (vector S H x i, vector S H y j, vector S H z h) ∈ JointPullback.support P x y z :=
  ⟨fun t => hS _ _ (i t).property, fun t => hS _ _ (j t).property, fun t => hS _ _ (h t).property⟩

omit [Fintype C] in
theorem raw_congr (f g : Lists F k l m → ℝ)
    (hS : ∀ i, ∀ a ∈ S i, AmbientTile.scaled (RingOfIntegers.basis F) H a ∈ P.Z i)
    (he : ∀ q ∈ JointPullback.support P x y z, f q = g q) :
    raw P S w H r d A B D u x y z f = raw P S w H r d A B D u x y z g := by
  unfold raw
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
  rw [he _ (mem_support P S H x y z hS i j h)]

theorem identity (f : Lists F k l m → ℝ) (g : C(JointCube.Box (Axis F) k l m,ℝ))
    (hS : ∀ i, ∀ a ∈ S i, AmbientTile.scaled (RingOfIntegers.basis F) H a ∈ P.Z i)
    (he : ∀ q ∈ JointPullback.support P x y z, g (JointCube.encode P.R q.1 q.2.1 q.2.2) = f q) :
    JointDiscrete.count P S w H r d A B D u x y z g = raw P S w H r d A B D u x y z f := by
  rw [sum_formula]
  exact raw_congr P S w H r d A B D u x y z _ _ hS he

end JointSamples
#print axioms JointSamples.congr
#print axioms JointSamples.embed_injective
#print axioms JointSamples.restrict
#print axioms JointSamples.mass_embed
#print axioms JointSamples.coords_embed
#print axioms JointSamples.freq_embed
#print axioms JointSamples.sum_formula
#print axioms JointSamples.mem_support
#print axioms JointSamples.raw_congr
#print axioms JointSamples.identity

