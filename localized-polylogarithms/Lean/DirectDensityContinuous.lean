import DirectDensityKernel
import DirectDensityIntegral

/-!
# Continuity of the fixed reference kernel

The test may be defined arbitrarily outside its compact support.
Any extension agrees after multiplication by the third head density.
-/
noncomputable section
open Finset PairedOne NumberField WeightFive.FourierCount MeasureTheory
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open GlobalSieve MainData CenterFamily HeadGeometry JointPhysical
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C)
    (h : T.card < r)
    {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
    (d : Coeff F) (f : (C → Axis F → ℝ) → ℝ)
    (hP : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0)
    (hf : ContinuousOn f (Set.univ.pi P.Z))

theorem paste_support (x : C → Vec F) (hx : x ∈ Set.univ.pi P.Z)
    (q : JointPullback.Space (Axis F) (len G.a T) (len G.b T) (len G.c T))
    (hq : q ∈ JointPullback.support P (G.x T h) (G.y T h) (G.z T h)) :
    G.paste T h x q ∈ Set.univ.pi P.Z := by
  refine Set.mem_univ_pi.mpr fun i => ?_
  obtain ⟨j,rfl⟩ := G.onto T h i
  rw [paste_at]
  rcases j with j|j|j|j
  · exact Set.mem_univ_pi.mp hx j.val
  · exact hq.1 j
  · exact hq.2.1 j
  · exact hq.2.2 j

include hP hf
theorem densityAt_continuous :
    ContinuousOn (Function.uncurry (G.densityAt T h P d f)) (G.region T h P) := by
  let K := Set.univ.pi P.Z
  have hK : IsCompact K := isCompact_univ_pi fun i => P.compact i
  let φ : C(K,ℝ) := ⟨fun p => f p,continuousOn_iff_continuous_restrict.mp hf⟩
  obtain ⟨g,_,he⟩ := φ.exists_restrict_eq_forall_mem_of_closed
    (fun _ => Set.mem_univ _) Set.univ_nonempty hK.isClosed
  have he' : ∀ a ∈ K, f a = g a := fun a ha => (DFunLike.congr_fun he ⟨a,ha⟩).symm
  refine (G.densityAt_cont T h P d g hP g.continuous).congr ?_
  rintro ⟨x,p⟩ hp
  simp only [Function.uncurry,densityAt]
  by_cases ht : G.solved T d x p ∈ P.Z (G.z T h).head
  · have hm := JointDelta.tuple_mem P (G.x T h) (G.y T h) (G.z T h) p _ hp.2 ht
    rw [he' _ (G.paste_support T h P x hp.1 _ hm)]
  · simp only [P.off _ _ ht, Complex.ofReal_zero,mul_zero,zero_mul]

theorem density_continuous : ContinuousOn (G.density T h P d f) (Set.univ.pi P.Z) := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  have hv := DirectDensityIntegral.nested
    (Measure.pi fun j => P.μ ((G.x T h).tail j)) (Measure.pi fun j => P.μ ((G.y T h).tail j))
    (Measure.pi fun j => P.μ ((G.z T h).tail j)) (P.μ (G.x T h).head) (P.μ (G.y T h).head)
    (compact P (G.x T h)) (compact P (G.y T h)) (compact P (G.z T h)) (P.compact _) (P.compact _)
    (tail_ae P (G.x T h)) (tail_ae P (G.y T h)) (tail_ae P (G.z T h))
    (GridIntegral.ae_support P _) (GridIntegral.ae_support P _)
    (isCompact_univ_pi fun i => P.compact i) (G.densityAt T h P d f)
    (G.densityAt_continuous T h P d f hP hf)
  exact Complex.continuous_re.comp_continuousOn hv

theorem density_uniform : UniformContinuousOn (G.density T h P d f) (Set.univ.pi P.Z) :=
  (isCompact_univ_pi fun i => P.compact i).uniformContinuousOn_of_continuous
    (G.density_continuous T h P d f hP hf)

end DirectLabels.Groups
#print axioms DirectLabels.Groups.paste_support
#print axioms DirectLabels.Groups.densityAt_continuous
#print axioms DirectLabels.Groups.density_continuous
#print axioms DirectLabels.Groups.density_uniform
