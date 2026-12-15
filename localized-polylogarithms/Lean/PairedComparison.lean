import PairedKappa
import PairedPrescriptionTests
import PairedSupportJoint

/-!
# Conditional comparison with the density in the mixed embedding

At most 2N products may be prescribed. The comparison below quantifies
over all tests after the scale has been chosen, including all choices
of the other coordinates of the prescribed vector. The argument for
the density does not divide an error estimate by a small atom.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric Real
open scoped Classical Topology
namespace PairedDensity
open GlobalSieve MainData TileScales PairCondition PairedCount HeadGeometry
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 780
set_option maxRecDepth 3800
variable {F : Type} [Field F] [NumberField F] {C : Type*} {ι : Type}
    (P : Family (Axis F) C) (p : Frame ι C) [DecidableEq ι] [Fintype ι]
    {A B D T : Finset ι} {N R n : ℕ}

variable {S : C → Finset (𝓞 F)} {w : C → 𝓞 F → ℝ}

def Comparison (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)
    (d : Coeff F) (N R n : ℕ) (M ε : ℝ) : Prop :=
  ∀ {I : Type} [DecidableEq I] [Fintype I] (f : Frame I C)
    {A B D : Finset I}, Groups A B D R → ∀ T : Finset I, T.card ≤ 2*N →
    ∀ v : I → 𝓞 F, (∀ i ∈ T, v i ∈ f.values S i) →
    0 < mass f S w T v ∧
    (∑ z ∈ fibre f S T v, mass f S w univ z) = mass f S w T v ∧
    ∀ ψ : (I → FreePairs.Vec F) → ℝ, FullTest P f ψ M →
      Tendsto (smallBall P f d A B D T (JointPaired.scale (height n) v) ψ) (𝓝[>] (0:ℝ))
        (𝓝 (density P f d A B D T (JointPaired.scale (height n) v) ψ)) ∧
      |kernel f S w (height n) R d A B D T v ψ -
        kappa d * density P f d A B D T (JointPaired.scale (height n) v) ψ| ≤ ε

theorem compare_at
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, mixedEmbedding.normAtPlace ν (TileApprox.chart F y) ≠ 0)
    (ht : ∀ i, ∑ x ∈ S i, w i x = 1)
    (hs : ∀ i, ∀ x ∈ S i, x ≠ 0 ∧
      AmbientTile.scaled (RingOfIntegers.basis F) (height n) x ∈ P.Z i)
    (d : Coeff F) {r q : ℝ} {hR : 10*N/3+1 ≤ R}
    (hm : Marginals P S w d N R n r q hR) :
    Comparison P S w d N R n (exp (q*n)) (exp (-r*n)) := by
  intro I _ _ f A B D g T hT v hv
  obtain ⟨hp,he,ha⟩ := hm f g T hT v hv
  refine ⟨hp,he,?_⟩
  intro ψ hψ
  obtain ⟨z,hz,hzv⟩ := extend_tuple f ht hv
  have hzs := (f.mem_support S z).mp hz
  have hn (i : I) (_hi : i ∈ T) : z i ≠ 0 := by
    obtain ⟨x,hx,y,hy,hxy⟩ := hzs i
    rw [← hxy]
    exact mul_ne_zero (hs _ x hx).1 (hs _ y hy).1
  have hb := scaled_mem P f (fun i x hx => (hs i x hx).2) hzs
  have hsmall : T.card < R := by omega
  have hl := reference_limit P f h (show 0 < height n from exp_pos _) z hn hb ψ
    (exp_pos _).le hψ d g hsmall
  have hes : ∀ i ∈ T, JointPaired.scale (height n) z i = JointPaired.scale (height n) v i := by
    intro i hi
    simp only [JointPaired.scale,hzv i hi]
  rw [average_congr P f d g hes,reference_congr P f d g hsmall hzv] at hl
  obtain ⟨hlim,hvalue⟩ := physical_limit P f d g hsmall _ v ψ hl
  refine ⟨hlim,?_⟩
  rw [← hvalue]
  exact ha ψ hψ

variable {M M' ε ε' : ℝ} {d : Coeff F}

theorem Comparison.weaken {P : Family (Axis F) C}
    (hc : Comparison P S w d N R n M ε) (hM : M' ≤ M) (hε : ε ≤ ε') :
    Comparison P S w d N R n M' ε' := by
  intro I _ _ f A B D g T hT v hv
  obtain ⟨hp,he,ha⟩ := hc f g T hT v hv
  refine ⟨hp,he,?_⟩
  intro ψ hψ
  obtain ⟨ht,hb⟩ := ha ψ (hψ.mono hM)
  exact ⟨ht,hb.trans hε⟩

theorem cross_term (hc : Comparison P S w d N R n (2*M^2) ε)
    (g : Groups A B D R) (hT : T.card ≤ 2*N)
    (v : ι → 𝓞 F) (hv : ∀ i ∈ T, v i ∈ p.values S i)
    (f k : (ι → FreePairs.Vec F) → ℝ)
    (hM : 0 ≤ M) (hf : FullTest P p f M) (hk : FullTest P p k M) :
    |kernel p S w (height n) R d A B D T v (fun x => f x * k x) -
      kappa d * density P p d A B D T (JointPaired.scale (height n) v)
        (fun x => f x * k x)| ≤ ε :=
  ((hc p g T hT v hv).2.2 _ (hf.mul hk hM)).2

end PairedDensity
#print axioms PairedDensity.compare_at
#print axioms PairedDensity.Comparison.weaken
#print axioms PairedDensity.cross_term
