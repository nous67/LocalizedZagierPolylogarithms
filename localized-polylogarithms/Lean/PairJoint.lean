import JointRaw
import PairCondition
import PairRange

/-!
# Conditioning by actual products of prescribed pairs

We average the signed count over all lifts of a supported prescription.
The comparison integral is evaluated directly at the three signed products
of the prescribed values. No choice of a preferred lift occurs in the result.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open scoped Classical
namespace PairJoint
open MainData GlobalSieve CenterFamily TileScales ShiftedMain ArcLaws EquationReduction
open JointCube PairedOne
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

open PairCondition JointPullback
variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : Family (Axis F) C)
  {ι : Type} [Fintype ι] {k l m : ℕ} (p : Frame ι C)
  (A B D : Finset ι) (d : Coeff F) (x : Labels C k) (y : Labels C l) (z : Labels C m)

def main (H : ℝ) (v : ι → 𝓞 F) (f : Space (Axis F) k l m → ℝ) : ℝ :=
  JointContinuous.value P
    ⟨H,2*A.card,2*B.card,2*D.card,
      d.a * ∏ i ∈ A, v i,d.b * ∏ i ∈ B, v i,d.c * ∏ i ∈ D, v i⟩ d x y z f

def elementary (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (H : ℝ) (R : ℕ) (f : Space (Axis F) k l m → ℝ) (u : C → 𝓞 F) : ℝ :=
  JointSamples.raw P S w H (2*R) d (p.labels A) (p.labels B) (p.labels D) u x y z f

omit [Fintype C] [Fintype ι] in
theorem value (S : C → Finset (𝓞 F)) (H : ℝ)
    (v : ι → 𝓞 F) (hv : p.Supported S v) (f : Space (Axis F) k l m → ℝ) :
    JointContinuous.raw P H d (p.labels A) (p.labels B) (p.labels D)
      (p.representative S v hv) x y z f = main P A B D d x y z H v f := by
  unfold JointContinuous.raw main
  rw [p.card,p.card,p.card,p.freeze_representative,p.freeze_representative,
    p.freeze_representative]

omit [Fintype C] in
theorem compare {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}
    (hw : ∀ i, ∀ a ∈ S i, 0 < w i a) {N R t : ℕ} {b q : ℝ}
    (ht : JointRaw.Estimate F P S w d (2*R) t b q) (hR : 10*N/3+1 ≤ R)
    (hab : Disjoint A B) (hac : Disjoint A D) (hbc : Disjoint B D)
    (hB : B.card ≤ A.card) (hD : D.card ≤ A.card) (hs : A.card+B.card+D.card ≤ 2*N)
    (hk : 2*A.card+k+1 = 2*R) (hl : 2*B.card+l+1 = 2*R) (hm : 2*D.card+m+1 = 2*R)
    (hx : x.avoids (p.labels B ∪ p.labels D)) (hy : y.avoids (p.labels A ∪ p.labels D))
    (hz : z.avoids (p.labels A ∪ p.labels B))
    (v : ι → 𝓞 F) (hv : p.Supported S v) (f : Space (Axis F) k l m → ℝ)
    (hf : ∀ u ∈ JointPullback.support P x y z, |f u| ≤ exp (q*t))
    (hf' : ∀ u ∈ JointPullback.support P x y z, ∀ u' ∈ JointPullback.support P x y z,
      |f u - f u'| ≤ exp (q*t) * dist u u') :
    |p.condition S w v (elementary P p A B D d x y z S w (height t) R f) -
      main P A B D d x y z (height t) v f| ≤ exp (-b*t) := by
  let M := fun u => JointContinuous.raw P (height t) d
    (p.labels A) (p.labels B) (p.labels D) u x y z f
  rw [← value P p A B D d x y z S _ v hv f]
  refine p.estimate S w hw v hv A B D d.a d.b d.c _ M _ ?_ ?_
  · exact fun u u' ha hb hc => JointContinuous.congr P (height t) d _ _ _ u u' x y z f ha hb hc
  · intro u hu
    have hbgt := (ExactCenters.paired_budget hB hD hs hR).1
    exact ht _ _ _ u x y z (p.disjoint hab) (p.disjoint hac) (p.disjoint hbc) hu
      (by rw [p.card]; exact hk) (by rw [p.card]; exact hl) (by rw [p.card]; exact hm)
      (by rw [p.card,p.card,p.card]; omega) hx hy hz f hf hf'

end PairJoint
#print axioms PairJoint.value
#print axioms PairJoint.compare
