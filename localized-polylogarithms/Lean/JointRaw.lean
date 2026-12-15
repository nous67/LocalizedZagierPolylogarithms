import JointCount
import JointSamples
import JointContinuous

/-!
# Uniform comparison for joint tests on the original supports

The conclusion uses the exact sum over the independent finite samples
and the integral obtained by solving for one head. Only restrictions of
the test to the product of the given compact supports matter.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace JointRaw
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
open JointCube PairedOne
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

open JointPullback
variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)

def Estimate (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (d : Coeff F) (r t : ℕ) (p q : ℝ) : Prop :=
  ∀ {k l m : ℕ} (A B D : Finset C) (u : C → 𝓞 F)
    (x : Labels C k) (y : Labels C l) (z : Labels C m),
    Disjoint A B → Disjoint A D → Disjoint B D →
    (∀ j ∈ A ∪ B ∪ D, u j ∈ S j) →
    A.card+k+1 = r → B.card+l+1 = r → D.card+m+1 = r →
    2*(A.card+B.card+D.card) - A.card + 2 ≤ r →
    x.avoids (B ∪ D) → y.avoids (A ∪ D) → z.avoids (A ∪ B) →
    ∀ f : Space (Axis F) k l m → ℝ,
    (∀ v ∈ JointPullback.support P x y z, |f v| ≤ exp (q*t)) →
    (∀ v ∈ JointPullback.support P x y z, ∀ v' ∈ JointPullback.support P x y z,
      |f v - f v'| ≤ exp (q*t) * dist v v') →
    |JointSamples.raw P S w (height t) r d A B D u x y z f -
      JointContinuous.raw P (height t) d A B D u x y z f| ≤ exp (-p*t)

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (r : ℕ) (p q : ℝ), 0 ≤ p → 0 ≤ q →
    ∀ᶠ t : ℕ in atTop, Estimate F P (S t) (w t) d r t p q

theorem absorb (K q : ℝ) :
    ∀ᶠ t : ℕ in atTop, K * exp (q*t) ≤ exp ((q+1)*t) := by
  have he : Tendsto (fun t : ℕ => exp t) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [he.eventually (eventually_ge_atTop K)] with t ht
  rw [add_mul,one_mul,Real.exp_add,mul_comm K]
  exact mul_le_mul_of_nonneg_left ht (exp_pos _).le

include h in
theorem uniform (hg : System F P S w) (ht : JointCount.Uniform F P S w) :
    Uniform F P S w := by
  intro d r p q hp hq
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl, ht d r p (q+1) hp (by positivity),
    absorb (2*max 1 P.R) q] with t hs hm hcost k l m A B D u x y z hab had hbd hu
    b₁ b₂ b₃ hbudget hx hy hz f hf hl
  have hv : ∀ i, ∀ v ∈ S t i, v ≠ 0 := fun i v hi => (hs.1.valid i v hi).1
  have hv' := fun i v hi => (hs.1.valid i v hi).2.2
  have hne := (AllCandidates.frozen_ne d hv hu).2.2
  let e := AllCandidates.full d hv (show (0:ℝ) < 1 from zero_lt_one) hab had hbd hu
  obtain ⟨g,hg',he⟩ := JointPullback.extend (exp_pos _).le
    (JointPullback.support_bound P x y z) f hf hl
  have htest : JointPrecision.Admissible (exp ((q+1)*t)) g :=
    ⟨fun a => (hg'.1 a).trans hcost,fun a b => (hg'.2 a b).trans
      (mul_le_mul_of_nonneg_right hcost dist_nonneg)⟩
  rw [← JointSamples.identity P (S t) (w t) (height t) r d A B D u x y z f g hv' he,
    ← JointContinuous.identity P (height t) d A B D u x y z f g h (exp_pos _) hne he]
  exact hm k l m e x y z ⟨b₁,b₂,b₃⟩ hbudget hx hy hz g htest

include h in
theorem laws [Nonempty C] :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      System F P S w ∧ Uniform F P S w := by
  obtain ⟨S,w,hg,ht⟩ := JointCount.laws F P h
  exact ⟨S,w,hg,uniform F P h hg ht⟩

end JointRaw
#print axioms JointRaw.absorb
#print axioms JointRaw.uniform
#print axioms JointRaw.laws
