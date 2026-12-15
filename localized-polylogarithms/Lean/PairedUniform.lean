import PairedComparison
import PairedPrescriptionFrame
import PairedSupportDensity

/-!
# One sequence for all the paired-label estimates

The simultaneous choices in this module have the same laws in the
weak convergence, in the support assertions and in the conditional
estimate. A finite family of coefficient triples may be fixed after
choosing that sequence. The implicit scale is uniform even in the
locations and values of the prescribed products.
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

open PairedSupport PairWeak

variable [Fintype C] {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

def Uniform (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop :=
  ∀ (d : Coeff F) (N R : ℕ), 10*N/3+1 ≤ R → ∀ r q : ℝ, 0 ≤ r → 0 ≤ q →
    ∀ᶠ n : ℕ in atTop, Comparison P (S n) (w n) d N R n (exp (q*n)) (exp (-r*n))

theorem paired_laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, mixedEmbedding.normAtPlace ν (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ),
      ArcLaws.System F P S w ∧
      (∀ {I : Type} [Fintype I] (f : Frame I C),
        (∀ᶠ n : ℕ in atTop, Valid P f (S n) (w n) (height n) (exp ((n:ℝ)^2)) (2*atomCap F C n)) ∧
        Tendsto (fun n => jointLaw f (S n) (w n) (height n)) atTop
          (𝓝 (ProbabilityMeasure.pi (fun i => limitLaw P f i)))) ∧
      Uniform P S w := by
  obtain ⟨S,w,hg,hw,hm⟩ := PairedSupport.laws P h
  refine ⟨S,w,hg,hw,?_⟩
  intro d N R hR r q hr hq
  filter_upwards [hg.sieve 0 0 le_rfl le_rfl,hm d N R hR r q hr hq] with n hs hn
  exact compare_at P (hR := hR) h hs.1.total
    (fun i x hx => ⟨(hs.1.valid i x hx).1,(hs.1.valid i x hx).2.2⟩) d hn

omit [Fintype C] in
theorem finite_uniform (hu : Uniform P S w) (J : Finset (Coeff F))
    (hR : 10*N/3+1 ≤ R) (M ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ J, Comparison P (S n) (w n) d N R n M ε := by
  have h₁ : Tendsto (fun n : ℕ => exp (n:ℝ)) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine (eventually_all_finset J).mpr fun d _ => ?_
  filter_upwards [hu d N R hR 1 1 zero_le_one zero_le_one,h₁.eventually (eventually_ge_atTop M),
    h₂.eventually (gt_mem_nhds hε)] with n hc hm he
  simp only [one_mul,neg_mul] at hc
  exact hc.weaken hm (le_of_lt he)

omit [Fintype C] in
/-- The two factors of the test may both vary with n and with the
prescription. The estimate is uniform under their stated bounds. -/
theorem equation_twenty (hu : Uniform P S w) (J : Finset (Coeff F))
    (N : ℕ) (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d ∈ J, ∀ {I : Type} [DecidableEq I] [Fintype I]
      (f : Frame I C) {A B D : Finset I}, Groups A B D (10*N/3+1) →
      ∀ T : Finset I, T.card ≤ 2*N → ∀ v : I → 𝓞 F, (∀ i ∈ T, v i ∈ f.values (S n) i) →
      ∀ u k : (I → FreePairs.Vec F) → ℝ, FullTest P f u M → FullTest P f k M →
      |kernel f (S n) (w n) (height n) (10*N/3+1) d A B D T v (fun x => u x * k x) -
        kappa d * density P f d A B D T (JointPaired.scale (height n) v)
          (fun x => u x * k x)| ≤ ε := by
  filter_upwards [finite_uniform P hu J (N := N) le_rfl (2*M^2) ε hε] with n hn
  intro d hd I _ _ f A B D g T hT v hv u k hu hk
  exact cross_term P f (hn d hd) g hT v hv u k hM hu hk

end PairedDensity
#print axioms PairedDensity.paired_laws
#print axioms PairedDensity.finite_uniform
#print axioms PairedDensity.equation_twenty
