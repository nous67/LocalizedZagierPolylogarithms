import PhysicalValue

/-!
# Positive linear functionals from an eliminated head

Three independent tail blocks and two remaining heads give a five-fold
iterated integral. The joint density and evaluation need be continuous
only on the compact product carrying the measures. Fubini identifies this
formula with the single product integral, so additivity does not require a
separate family of five successive integrability hypotheses.
-/
noncomputable section
open MeasureTheory Filter
open scoped ComplexOrder
namespace JointIntegral
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {X Y Z I J T : Type*}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace I] [MeasurableSpace J]
  (μ : Measure X) (ν : Measure Y) (ρ : Measure Z) (α : Measure I) (β : Measure J)
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
  [IsFiniteMeasure α] [IsFiniteMeasure β]

theorem nested {f : X × Y × Z × I × J → ℂ}
    (hf : Integrable f (μ.prod (ν.prod (ρ.prod (α.prod β))))) :
    (∫ p, f p ∂μ.prod (ν.prod (ρ.prod (α.prod β)))) =
      ∫ x, ∫ y, ∫ z, ∫ i, ∫ j, f (x,y,z,i,j) ∂β ∂α ∂ρ ∂ν ∂μ := by
  rw [integral_prod f hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  apply integral_congr_ae
  filter_upwards [hx.prod_right_ae] with y hy
  rw [integral_prod _ hy]
  apply integral_congr_ae
  filter_upwards [hy.prod_right_ae] with z hz
  exact integral_prod _ hz

omit [IsFiniteMeasure μ] in
private theorem supported {K : Set X} {L : Set Y}
    (hK : MeasurableSet K) (hL : MeasurableSet L)
    (hk : ∀ᵐ x ∂μ, x ∈ K) (hl : ∀ᵐ y ∂ν, y ∈ L) :
    ∀ᵐ p ∂μ.prod ν, p ∈ K ×ˢ L := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (hK.prod hL)).mpr
  filter_upwards [hk] with x hx
  filter_upwards [hl] with y hy
  exact ⟨hx,hy⟩

variable [TopologicalSpace X] [T2Space X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [BorelSpace Y] [SecondCountableTopology Y]
  [TopologicalSpace Z] [T2Space Z] [BorelSpace Z] [SecondCountableTopology Z]
  [TopologicalSpace I] [T2Space I] [BorelSpace I] [SecondCountableTopology I]
  [TopologicalSpace J] [T2Space J] [BorelSpace J] [SecondCountableTopology J]
  {K : Set X} {L : Set Y} {M : Set Z} {A : Set I} {B : Set J}
  (hK : IsCompact K) (hL : IsCompact L) (hM : IsCompact M)
  (hA : IsCompact A) (hB : IsCompact B)
  (hk : ∀ᵐ x ∂μ, x ∈ K) (hl : ∀ᵐ y ∂ν, y ∈ L) (hm : ∀ᵐ z ∂ρ, z ∈ M)
  (ha : ∀ᵐ i ∂α, i ∈ A) (hb : ∀ᵐ j ∂β, j ∈ B)

include hK hL hM hA hB hk hl hm ha hb

theorem integrable {f : X × Y × Z × I × J → ℂ}
    (hf : ContinuousOn f (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B)) :
    Integrable f (μ.prod (ν.prod (ρ.prod (α.prod β)))) := by
  have h₁ := supported α β hA.measurableSet hB.measurableSet ha hb
  have h₂ := supported ρ _ hM.measurableSet (hA.prod hB).measurableSet hm h₁
  have h₃ := supported ν _ hL.measurableSet (hM.prod (hA.prod hB)).measurableSet hl h₂
  have h₄ := supported μ _ hK.measurableSet (hL.prod (hM.prod (hA.prod hB))).measurableSet hk h₃
  have hInt := hf.integrableOn_compact (μ := μ.prod (ν.prod (ρ.prod (α.prod β))))
    (hK.prod (hL.prod (hM.prod (hA.prod hB))))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h₄] at hInt

theorem add {f g : X × Y × Z × I × J → ℂ}
    (hf : ContinuousOn f (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B))
    (hg : ContinuousOn g (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B)) :
    (∫ x, ∫ y, ∫ z, ∫ i, ∫ j, (f (x,y,z,i,j) + g (x,y,z,i,j)) ∂β ∂α ∂ρ ∂ν ∂μ) =
      (∫ x, ∫ y, ∫ z, ∫ i, ∫ j, f (x,y,z,i,j) ∂β ∂α ∂ρ ∂ν ∂μ) +
      (∫ x, ∫ y, ∫ z, ∫ i, ∫ j, g (x,y,z,i,j) ∂β ∂α ∂ρ ∂ν ∂μ) := by
  have uf := integrable μ ν ρ α β hK hL hM hA hB hk hl hm ha hb hf
  have ug := integrable μ ν ρ α β hK hL hM hA hB hk hl hm ha hb hg
  exact (nested μ ν ρ α β (uf.add ug)).symm.trans ((integral_add uf ug).trans
    (congrArg₂ (· + ·) (nested μ ν ρ α β uf) (nested μ ν ρ α β ug)))

variable [TopologicalSpace T] {w : X × Y × Z × I × J → ℂ} {e : X × Y × Z × I × J → T}
  (hw : ContinuousOn w (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B))
  (he : ContinuousOn e (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B))

def functional : C(T,ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∫ x, ∫ y, ∫ z, ∫ i, ∫ j,
    w (x,y,z,i,j) * (f (e (x,y,z,i,j)) : ℂ) ∂β ∂α ∂ρ ∂ν ∂μ).re
  map_add' f g := by
    have hu (q : C(T,ℝ)) :
        ContinuousOn (fun p => w p * (q (e p) : ℂ)) (K ×ˢ L ×ˢ M ×ˢ A ×ˢ B) :=
      hw.mul ((Complex.continuous_ofReal.comp q.continuous).comp_continuousOn he)
    have ht := add μ ν ρ α β hK hL hM hA hB hk hl hm ha hb (hu f) (hu g)
    simp only [ContinuousMap.add_apply,Complex.ofReal_add,mul_add]
    exact congrArg Complex.re ht
  map_smul' r f := by
    have hswap (z q : ℂ) : z * ((r : ℂ) * q) = (r : ℂ) * (z * q) := mul_left_comm _ _ _
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply,
      Complex.ofReal_mul,hswap,integral_const_mul]
    simp

theorem functional_apply (f : C(T,ℝ)) :
    functional μ ν ρ α β hK hL hM hA hB hk hl hm ha hb hw he f =
    (∫ x, ∫ y, ∫ z, ∫ i, ∫ j,
    w (x,y,z,i,j) * (f (e (x,y,z,i,j)) : ℂ) ∂β ∂α ∂ρ ∂ν ∂μ).re := rfl

theorem positive (hp : ∀ p ∈ K ×ˢ L ×ˢ M ×ˢ A ×ˢ B, 0 ≤ w p) :
    ∀ f : C(T,ℝ), (∀ z, 0 ≤ f z) →
    0 ≤ functional μ ν ρ α β hK hL hM hA hB hk hl hm ha hb hw he f := by
  intro f hf
  rw [functional_apply]
  refine (Complex.nonneg_iff.mp ?_).1
  apply integral_nonneg_of_ae
  filter_upwards [hk] with x hx
  apply integral_nonneg_of_ae
  filter_upwards [hl] with y hy
  apply integral_nonneg_of_ae
  filter_upwards [hm] with z hz
  apply integral_nonneg_of_ae
  filter_upwards [ha] with i hi
  apply integral_nonneg_of_ae
  filter_upwards [hb] with j hj
  exact mul_nonneg (hp (x,y,z,i,j) ⟨hx,hy,hz,hi,hj⟩) (Complex.zero_le_real.mpr (hf _))

end JointIntegral
#print axioms JointIntegral.nested
#print axioms JointIntegral.integrable
#print axioms JointIntegral.add
#print axioms JointIntegral.functional_apply
#print axioms JointIntegral.positive
