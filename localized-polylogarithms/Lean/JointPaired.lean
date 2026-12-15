import PairConditionSamples
import FreePairs

/-!
# Pairing the three lists of free samples

The equation event, the test and every scaling factor descend to products
of pairs. Each product is counted with the sum of the elementary masses
over all its factorizations in the two corresponding supports.
-/
noncomputable section
open NumberField Finset WeightFive.FourierCount
open scoped Classical
namespace JointPaired
open MainData CenterFamily GlobalSieve PairedOne PairCondition
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] {k l m : ℕ}
    (P : Family (Axis F) C) (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (H : ℝ) (R : ℕ) (d : Coeff F) (A B D : Finset C) (u : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m)
    (s : ι₁ ⊕ ι₁ ≃ Option (Fin k)) (t : ι₂ ⊕ ι₂ ≃ Option (Fin l))
    (v : ι₃ ⊕ ι₃ ≃ Option (Fin m)) (a b c : 𝓞 F)
    (q₁ : Frame ι₁ C) (q₂ : Frame ι₂ C) (q₃ : Frame ι₃ C)
    (φ : FreePairs.Output F ι₁ ι₂ ι₃ → ℝ)

def slots : FreePairs.Slots ι₁ ι₂ ι₃ k l m where
  a i := (s (.inl i),s (.inr i))
  b i := (t (.inl i),t (.inr i))
  c i := (v (.inl i),v (.inr i))

def scale {ι : Type*} (y : ι → 𝓞 F) :=
  fun i => AmbientTile.scaled (RingOfIntegers.basis F) (H^2) (y i)

def test (i : ι₁ → 𝓞 F) (j : ι₂ → 𝓞 F) (h : ι₃ → 𝓞 F) : ℝ :=
  if a * (∏ r, i r) + b * (∏ r, j r) + c * (∏ r, h r) = 0
  then φ (scale H i, scale H j, scale H h)
  else 0

/-- The pair laws use scale H², so the common product scale is (H²)^R. -/
def count : ℝ :=
  ((H^2)^R)^Fintype.card (Axis F) *
    ∑ i ∈ q₁.support S, (∏ r, q₁.marginal S w r (i r)) *
      ∑ j ∈ q₂.support S, (∏ r, q₂.marginal S w r (j r)) *
        ∑ h ∈ q₃.support S, (∏ r, q₃.marginal S w r (h r)) * test H a b c φ i j h

omit [Fintype C] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] in
theorem scaled (i : JointSamples.Sample S x) (j : JointSamples.Sample S y)
    (h : JointSamples.Sample S z) :
    FreePairs.project F (slots s t v)
      (JointSamples.vector S H x i, JointSamples.vector S H y j, JointSamples.vector S H z h) =
      (scale H (pairVector s S x i), scale H (pairVector t S y j), scale H (pairVector v S z h)) :=
  FreePairs.scaled F (slots s t v) H (fun r => (i r).val) (fun r => (j r).val) (fun r => (h r).val)

omit [Fintype C] in
theorem identity (hx : q₁.Matches s x) (hy : q₂.Matches t y) (hz : q₃.Matches v z) :
    JointSamples.raw P S w H (2*R) d A B D u x y z
      (fun q => φ (FreePairs.project F (slots s t v) q)) =
    count S w H R (freeze d.a A u) (freeze d.b B u) (freeze d.c D u) q₁ q₂ q₃ φ := by
  unfold JointSamples.raw count
  rw [pow_mul,← q₁.push_samples s S w x hx]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← q₂.push_samples t S w y hy, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← q₃.push_samples v S w z hz, mul_sum, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  simp only [pairValue s S x i,pairValue t S y j,pairValue v S z h,scaled]
  unfold test
  split <;> ring

end JointPaired
#print axioms JointPaired.scaled
#print axioms JointPaired.identity

