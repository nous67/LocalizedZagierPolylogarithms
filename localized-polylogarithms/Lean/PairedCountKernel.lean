import PairedCountFrame

/-!
# The normalized marginal of one fixed equation measure

The equation measure uses one tuple of paired labels, independently
of which coordinates will be prescribed. Its signed marginal divided
by the corresponding product probability is exactly the free count.
-/

noncomputable section
open NumberField Finset WeightFive.FourierCount
open scoped Classical
namespace PairedCount
open MainData GlobalSieve TileScales PairCondition
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] {C : Type*} {ι : Type}
    (p : Frame ι C) (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)

def mass (T : Finset ι) (v : ι → 𝓞 F) : ℝ :=
  ∏ i ∈ T, p.marginal S w i (v i)

theorem mass_pos [Fintype ι] (hw : ∀ i, ∀ a ∈ S i, 0 < w i a)
    (T : Finset ι) {v : ι → 𝓞 F} (hv : v ∈ p.support S) :
    0 < mass p S w T v :=
  prod_pos fun i _ => p.marginal_pos S w hw i _ ((p.mem_values S i _).mpr
    ((p.mem_support S v).mp hv i))

variable [DecidableEq ι] [Fintype ι] {A B D T X Y Z : Finset ι}

theorem mass_glue (e : Partition T X Y Z) (v : ι → 𝓞 F)
    (x : X → 𝓞 F) (y : Y → 𝓞 F) (z : Z → 𝓞 F) :
    mass p S w univ (glue v x y z) =
      mass p S w T v * (mass (cut p X) S w univ x *
        (mass (cut p Y) S w univ y * mass (cut p Z) S w univ z)) := by
  let r := glue v x y z
  have aux (U : Finset ι) :
      mass p S w U r = mass (cut p U) S w univ (part U r) :=
    (prod_coe_sort U (fun i => p.marginal S w i (r i))).symm
  have he : mass p S w T r = mass p S w T v :=
    prod_congr rfl fun i hi => congrArg (p.marginal S w i) (e.frozen v x y z i hi)
  have h := e.parts v x y z
  have hx : part X r = x := congrArg Prod.fst h
  have hy : part Y r = y := congrArg (fun t => t.2.1) h
  have hz : part Z r = z := congrArg (fun t => t.2.2) h
  have hm : mass p S w univ r = mass p S w T r *
      (mass p S w X r * (mass p S w Y r * mass p S w Z r)) := by
    unfold mass
    rw [← e.all,prod_union (disjoint_union_right.mpr
      ⟨e.tx,disjoint_union_right.mpr ⟨e.ty,e.tz⟩⟩),
      prod_union (disjoint_union_right.mpr ⟨e.xy,e.xz⟩),prod_union e.yz]
  rw [hm,he,aux X,aux Y,aux Z,hx,hy,hz]

omit [Fintype ι] in
theorem prod_frozen (U : Finset ι) {v z : ι → 𝓞 F} (h : ∀ i ∈ T, z i = v i) :
    (∏ i ∈ U, z i) = (∏ i ∈ U ∩ T, v i) * ∏ i, part (U \ T) z i := by
  have h₁ : Disjoint (U ∩ T) (U \ T) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
  have h₂ : (U ∩ T) ∪ (U \ T) = U := by
    ext i
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  calc
    _ = ∏ i ∈ (U ∩ T) ∪ (U \ T), z i := by rw [h₂]
    _ = _ := by
      rw [prod_union h₁,prod_congr (s₁ := U ∩ T) (f := z) (g := v) rfl
        (fun i hi => h i (mem_inter.mp hi).2)]
      exact congrArg (_ * ·) (prod_coe_sort (U \ T) z).symm

variable [NumberField F] (H : ℝ) (R : ℕ) (d : Coeff F)

omit [DecidableEq ι] in
def equation (A B D : Finset ι) (z : ι → 𝓞 F) : Prop :=
  d.a * (∏ i ∈ A, z i) + d.b * (∏ i ∈ B, z i) + d.c * (∏ i ∈ D, z i) = 0

/-- The solution mass depends on the three full groups and the
coefficients. It is independent of the prescribed set. -/
def solution (A B D : Finset ι) (z : ι → 𝓞 F) : ℝ :=
  if equation d A B D z then ((H^2)^R)^Fintype.card (Axis F) * mass p S w univ z
  else 0

def kernel (A B D T : Finset ι) (v : ι → 𝓞 F) (ψ : (ι → FreePairs.Vec F) → ℝ) : ℝ :=
  (∑ z ∈ fibre p S T v, solution p S w H R d A B D z * ψ (JointPaired.scale H z)) /
    mass p S w T v

def insertTest (X Y Z : Finset ι) (v : ι → 𝓞 F) (ψ : (ι → FreePairs.Vec F) → ℝ)
    (r : FreePairs.Output F X Y Z) : ℝ :=
  ψ (glue (JointPaired.scale H v) r.1 r.2.1 r.2.2)

omit [Fintype ι] in
theorem scale_glue (v : ι → 𝓞 F) (x : X → 𝓞 F) (y : Y → 𝓞 F) (z : Z → 𝓞 F) :
    JointPaired.scale H (glue v x y z) = glue (JointPaired.scale H v)
        (JointPaired.scale H x) (JointPaired.scale H y) (JointPaired.scale H z) := by
  funext i
  unfold JointPaired.scale glue
  split_ifs <;> rfl

theorem equation_glue (g : Groups A B D R) (v : ι → 𝓞 F)
    (x : ↥(A \ T) → 𝓞 F) (y : ↥(B \ T) → 𝓞 F) (z : ↥(D \ T) → 𝓞 F) :
    equation d A B D (glue v x y z) ↔
      d.a * (∏ i ∈ A ∩ T, v i) * (∏ i, x i) +
      d.b * (∏ i ∈ B ∩ T, v i) * (∏ i, y i) +
      d.c * (∏ i ∈ D ∩ T, v i) * (∏ i, z i) = 0 := by
  have h := (g.partition T).parts v x y z
  have hf := (g.partition T).frozen v x y z
  have hx : part (A \ T) (glue v x y z) = x := congrArg Prod.fst h
  have hy : part (B \ T) (glue v x y z) = y := congrArg (fun t => t.2.1) h
  have hz : part (D \ T) (glue v x y z) = z := congrArg (fun t => t.2.2) h
  rw [equation,prod_frozen A hf,prod_frozen B hf,prod_frozen D hf,hx,hy,hz]
  simp only [mul_assoc]

theorem kernel_eq (hw : ∀ i, ∀ a ∈ S i, 0 < w i a)
    (g : Groups A B D R) (T : Finset ι) {v : ι → 𝓞 F} (hv : v ∈ p.support S)
    (ψ : (ι → FreePairs.Vec F) → ℝ) :
    kernel p S w H R d A B D T v ψ =
    count (A ∩ T) (B ∩ T) (D ∩ T) d
      (cut p (A \ T)) (cut p (B \ T)) (cut p (D \ T))
      (insertTest H (A \ T) (B \ T) (D \ T) v ψ) S w H R v := by
  rw [kernel,div_eq_iff (mass_pos p S w hw T hv).ne',fibre_sum p S (g.partition T) hv,
    count,JointPaired.count]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  rw [solution,equation_glue R d g v x y z,mass_glue p S w (g.partition T),scale_glue]
  unfold JointPaired.test insertTest mass
  split_ifs <;> ring

end PairedCount
#print axioms PairedCount.mass_pos
#print axioms PairedCount.mass_glue
#print axioms PairedCount.prod_frozen
#print axioms PairedCount.scale_glue
#print axioms PairedCount.equation_glue
#print axioms PairedCount.kernel_eq
