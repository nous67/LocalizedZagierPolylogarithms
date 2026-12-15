import PairedSupportJoint
import WeightedDensity
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Lebesgue continuity sets for paired product laws

Fixing the left multiplier gives a real linear automorphism whenever
its norm at each archimedean place is nonzero. Hence the pair gives
zero mass to every Lebesgue null set. Finite products retain this
property, so a Lebesgue null boundary suffices for tuple convergence.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairedSupport
open GlobalSieve TileScales FreePairs PairCondition PairWeak
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [NumberField F] {C ι : Type*}
  (P : Family (Axis F) C) (p : Frame ι C)

def mulEquiv (x : Vec F)
    (hx : ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0) :
    Vec F ≃L[ℝ] Vec F := by
  let f : Vec F →ₗ[ℝ] Vec F :=
    { toFun := pair F x
      map_add' := by intros; simp only [pair,map_add,mul_add]
      map_smul' := by intros; simp only [pair,map_smul,mul_smul_comm,RingHom.id_apply] }
  have hi : Function.Injective f := injective_pair x hx
  exact (LinearEquiv.ofBijective f ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv

theorem preimage_null (x : Vec F)
    (hx : ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0)
    {A : Set (Vec F)} (hA : volume A = 0) :
    volume (pair F x ⁻¹' A) = 0 := by
  change volume (mulEquiv x hx ⁻¹' A) = 0
  have h : (mulEquiv x hx).symm '' A = mulEquiv x hx ⁻¹' A :=
    (mulEquiv x hx).symm.image_eq_preimage A
  rw [← h,Measure.addHaar_image_continuousLinearEquiv,hA,mul_zero]

variable (hu : ∀ j, ∀ x ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0)
include hu

theorem limit_ac (i : ι) : (limitLaw P p i : Measure (Vec F)) ≪ volume := by
  letI := P.prob (p.right i)
  refine Measure.AbsolutelyContinuous.mk fun A hA hz => ?_
  rw [limitLaw_eq,Measure.map_apply (continuous_pair F).measurable hA,
    Measure.prod_apply ((continuous_pair F).measurable hA)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [GridIntegral.ae_support P (p.left i)] with x hx
  have h : P.μ (p.right i) ≪ volume := by
    rw [WeightedDensity.measure_eq]
    exact withDensity_absolutelyContinuous _ _
  exact h (preimage_null x (hu _ x hx) hz)

variable [Fintype ι]

/-- Formula for a joint density, with no smoothness assumed of a chosen
representative of the Radon–Nikodym derivative. -/
theorem joint_density :
    Measure.pi (fun i => μ P p i) = volume.withDensity (fun z : ι → Vec F =>
      ENNReal.ofReal (∏ i, ((μ P p i).rnDeriv volume (z i)).toReal)) := by
  let f (i : ι) (x : Vec F) := ((μ P p i).rnDeriv volume x).toReal
  have hf (i : ι) : Integrable (f i) volume := Measure.integrable_toReal_rnDeriv
  have hn (i : ι) (x : Vec F) : 0 ≤ f i x := ENNReal.toReal_nonneg
  have hd (i : ι) (s : Set (Vec F)) : ∫ x in s, f i x = (μ P p i).real s :=
    Measure.setIntegral_toReal_rnDeriv (limit_ac P p hu i) s
  have hi : Integrable (fun x : ι → Vec F => ∏ i, f i (x i)) volume :=
    Integrable.fintype_prod hf
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
      (ae_of_all _ (fun x => prod_nonneg fun i _ => hn i (x i))),
    volume_pi,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod f]
  simp only [hd]
  rw [ENNReal.ofReal_prod_of_nonneg (f := fun i => (μ P p i).real (s i))
    (fun i _ => ENNReal.toReal_nonneg)]
  exact prod_congr rfl fun i _ => ofReal_measureReal (measure_ne_top (μ P p i) (s i))

theorem joint_ac : Measure.pi (fun i => μ P p i) ≪ volume := by
  rw [joint_density P p hu]
  exact withDensity_absolutelyContinuous _ _

variable [Fintype C] {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

theorem joint_volume_cell (G : ArcLaws.System F P S w) (A : Set (ι → Vec F))
    (hA : volume (frontier A) = 0) :
    Tendsto (fun t => ∑ z ∈ p.support (S t)
      with (fun i => scale ((height t)^2) (z i)) ∈ A, ∏ i, p.marginal (S t) (w t) i (z i))
      atTop (𝓝 ((Measure.pi (fun i => μ P p i)).real A)) :=
  joint_cell P p G A (joint_ac P p hu hA)

end PairedSupport

#print axioms PairedSupport.preimage_null
#print axioms PairedSupport.limit_ac
#print axioms PairedSupport.joint_density
#print axioms PairedSupport.joint_ac
#print axioms PairedSupport.joint_volume_cell
