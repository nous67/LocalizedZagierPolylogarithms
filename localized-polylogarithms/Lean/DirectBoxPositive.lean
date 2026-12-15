import DirectBoxIntegral
import Midpoint

/-!
# Positivity of a conditional density at a regular interior witness
-/
noncomputable section
open NumberField Finset MeasureTheory Filter WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open GlobalSieve MainData JointPhysical HeadGeometry
open scoped Classical
namespace DirectLabels.Groups
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 200000

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (T : Finset C)
  (h : T.card < r)
  {F : Type} [Field F] [NumberField F] (P : Family (Axis F) C)
  (f : (C → Vec F) → ℝ)
  (hP : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, normAtPlace ν (TileApprox.chart F y) ≠ 0)
  (hs : ∀ i, P.Z i ⊆ (P.μ i).support)
  (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
  (hf : ContinuousOn f (Set.univ.pi P.Z)) (hn : ∀ z, 0 ≤ f z)

include hP hs hp hf hn in
theorem density_of_witness {x : C → Vec F} (hx : x ∈ Set.univ.pi P.Z) (p : G.Params T F)
    (hi : p ∈ interior (domain P (G.x T h) (G.y T h) (G.z T h)))
    (hr : G.solved T (Midpoint.coeff F) x p ∈ interior (P.Z (G.z T h).head))
    (hw : 0 < f (G.paste T h x (JointDelta.tuple p (G.solved T (Midpoint.coeff F) x p)))) :
    0 < G.density T h P (Midpoint.coeff F) f x := by
  letI hμ (i : C) : IsProbabilityMeasure (P.μ i) := P.prob _
  let d := Midpoint.coeff F
  have hmaps : Set.MapsTo (fun u : G.Params T F => (x,u))
      (domain P (G.x T h) (G.y T h) (G.z T h)) (G.region T h P) := fun _ hq => ⟨hx,hq⟩
  have hco : Continuous (fun u : G.Params T F => (x,u)) := continuous_const.prodMk continuous_id
  have hc := (G.densityAt_continuous T h P d f hP hf).comp hco.continuousOn hmaps
  change ContinuousOn (G.densityAt T h P d f x)
      (domain P (G.x T h) (G.y T h) (G.z T h)) at hc
  have hm (q : G.Params T F) :
      (G.densityAt T h P d f x q).re =
        |(action (G.third T d x q)).det|⁻¹ * P.ρ (G.z T h).head (G.solved T d x q) *
        (series d).re * f (G.paste T h x (JointDelta.tuple q (G.solved T d x q))) := by
    simp only [densityAt,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero]
  have ht := interior_subset hi
  have hz : (action (G.third T d x p)).det ≠ 0 :=
    JointDelta.det_ne _ (G.third_valid T h P d hP (x,p) ⟨hx,ht⟩)
  refine DirectBox.nested_positive
    (Measure.pi fun j => P.μ ((G.x T h).tail j)) (Measure.pi fun j => P.μ ((G.y T h).tail j))
    (Measure.pi fun j => P.μ ((G.z T h).tail j)) (P.μ (G.x T h).head) (P.μ (G.y T h).head)
    (compact P (G.x T h)) (compact P (G.y T h)) (compact P (G.z T h)) (P.compact _) (P.compact _)
    (tail_ae P (G.x T h)) (tail_ae P (G.y T h)) (tail_ae P (G.z T h))
    (GridIntegral.ae_support P _) (GridIntegral.ae_support P _)
    (G.densityAt T h P d f x) hc ?_ p hi ?_ ?_
  · intro q
    rw [hm]
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (WeightedDensity.nonneg _ _ _)) (Midpoint.positive F).le) (hn _)
  · have aux {k : ℕ} (a : PairedOne.Labels C k) (t : Tail F k) (hmem : t ∈ support P a) :
        t ∈ (Measure.pi fun j => P.μ (a.tail j)).support :=
      DirectBox.support_pi _ _ fun j => hs _ (Set.mem_univ_pi.mp hmem j)
    exact DirectBox.support_prod (aux _ _ ht.1) (DirectBox.support_prod (aux _ _ ht.2.1)
      (DirectBox.support_prod (aux _ _ ht.2.2.1) (DirectBox.support_prod
        (hs _ ht.2.2.2.1) (hs _ ht.2.2.2.2))))
  · rw [hm]
    exact mul_pos (mul_pos (mul_pos (inv_pos.mpr (abs_pos.mpr hz)) (hp _ _ hr))
      (Midpoint.positive F)) hw

end DirectLabels.Groups
#print axioms DirectLabels.Groups.density_of_witness
