import GoncharovFiveCut
import GoncharovFunctionalEquation

/-!
# Period sums with cofinally vanishing differential

For a finite family of functions on the complex plane it is enough
that the differential factors through the full weight-two cut away
from finitely many points per summand. The open complement of all
exceptional points is connected. Continuity gives the values at the
exceptional points themselves.
-/
noncomputable section
open scoped Classical TensorProduct Topology
open Filter GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBW
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

theorem constant_cofinite {f : ℂ → ℝ} (hc : Continuous f)
    (hd : ∀ᶠ z in cofinite, HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) z)
    (a b : ℂ) : f a = f b := by
  let E := {z | ¬ HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) z}
  have he : E.Finite := eventually_cofinite.mp hd
  have ho := he.isClosed.isOpen_compl
  have hp : IsConnected Eᶜ := he.countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have ht (z : ℂ) (hz : z ∈ Eᶜ) : HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) z :=
    not_not.mp hz
  obtain ⟨p,hp'⟩ := hp.nonempty
  have hq : ∀ᶠ z in cofinite, f z = f p := by
    filter_upwards [hd] with z hz
    exact ho.is_const_of_fderiv_eq_zero hp.isPreconnected
      (fun x hx => (ht x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (ht x hx).fderiv) (not_not.mpr hz) hp'
  have h (x : ℂ) : f x = f p := by
    have hx : Tendsto f (𝓝[≠] x) (𝓝 (f x)) := (hc.tendsto x).mono_left nhdsWithin_le_nhds
    have hy : Tendsto f (𝓝[≠] x) (𝓝 (f p)) :=
      tendsto_const_nhds.congr' ((hq.filter_mono (nhdsNE_le_cofinite x)).mono fun _ h => h.symm)
    exact tendsto_nhds_unique hx hy
  exact (h a).trans (h b).symm

variable {K : Type} [Field K]

def action (L : Full.G K →ₗ[ℚ] ℝ) (M : Full.G K →ₗ[ℚ] ℂ) (h : ℂ) :
    Full.Square (Arel K) →ₗ[ℚ] ℝ :=
  let π := LinearMap.snd ℚ (A K) (Full.G K)
  let d := (Complex.imLm.restrictScalars ℚ).comp ((LinearMap.mulLeft ℚ h).comp M)
  TensorProduct.lift ((LinearMap.mul ℚ ℝ).compl₁₂ (L.comp π) (d.comp π))

theorem action_poly (L : Full.G K →ₗ[ℚ] ℝ) (M : Full.G K →ₗ[ℚ] ℂ) (h : ℂ) (x : K) :
    action L M h (Full.d K ((affine K).poly 2 x)) =
      L (Full.log x) * (h * M (Full.log (1-x))).im -
      L (Full.log (1-x)) * (h * M (Full.log x)).im := by
  rw [affine_cut_two,map_neg,Full.wedge,map_sub,neg_sub]
  simp only [action,TensorProduct.lift.tmul]
  rfl

theorem cut_zero {y : A K} (h : cutMod (R 1 K) y = 0) : Full.d K y = 0 := by
  have h0 : R 1 K ≤ LinearMap.ker (LinearMap.id : A K →ₗ[ℚ] A K) := by
    rw [R_one]
    exact bot_le
  have ht := cutMod_factor (LinearMap.id : Full.G K →ₗ[ℚ] Full.G K)
    (LinearMap.id : A K →ₗ[ℚ] A K) h0 h
  have hi : (LinearMap.id : A K →ₗ[ℚ] A K).prodMap
      (LinearMap.id : Full.G K →ₗ[ℚ] Full.G K) = LinearMap.id := rfl
  simpa only [hi,TensorProduct.map_id,LinearMap.id_apply] using ht

theorem family_const (D : K → ℂ → ℝ) (hc : ∀ x, Continuous (D x))
    (L : ℂ → Full.G K →ₗ[ℚ] ℝ) (M : ℂ → Full.G K →ₗ[ℚ] ℂ)
    (hd : ∀ x, ∀ᶠ z in cofinite, ∃ T : ℂ →L[ℝ] ℝ,
      HasFDerivAt (D x) T z ∧ ∀ h : ℂ, T h = action (L z) (M z) h (Full.d K ((affine K).poly 2 x)))
    (c : K →₀ ℚ) (hcut : Full.d K (∑ x ∈ c.support, c x • (affine K).poly 2 x) = 0)
    (a b : ℂ) :
    (∑ x ∈ c.support, c x • D x a) = ∑ x ∈ c.support, c x • D x b := by
  let f : ℂ → ℝ := fun z => ∑ x ∈ c.support, c x • D x z
  have hf : Continuous f := continuous_finset_sum _ fun x _ => (hc x).const_smul (c x)
  refine constant_cofinite hf ?_ a b
  filter_upwards [(eventually_all_finset c.support).mpr (fun x _ => hd x)] with z hz
  let T : K → ℂ →L[ℝ] ℝ := fun x => fderiv ℝ (D x) z
  have hT (x : K) (hx : x ∈ c.support) : HasFDerivAt (D x) (T x) z ∧
      ∀ h : ℂ, T x h = action (L z) (M z) h (Full.d K ((affine K).poly 2 x)) := by
    obtain ⟨t,ht,he⟩ := hz x hx
    unfold T
    rw [ht.fderiv]
    exact ⟨ht,he⟩
  have hz0 : ∑ x ∈ c.support, c x • T x = 0 := by
    apply ContinuousLinearMap.ext
    intro h
    rw [ContinuousLinearMap.sum_apply,ContinuousLinearMap.zero_apply]
    have ha := congrArg (action (L z) (M z) h) hcut
    simp only [map_sum,map_smul,map_zero] at ha
    refine Eq.trans (Finset.sum_congr rfl ?_) ha
    intro x hx
    rw [ContinuousLinearMap.smul_apply,(hT x hx).2]
  rw [← hz0]
  exact HasFDerivAt.fun_sum (A := fun x => c x • D x) fun x hx => (hT x hx).1.const_smul _

end GoncharovBW
#print axioms GoncharovBW.constant_cofinite
#print axioms GoncharovBW.action_poly
#print axioms GoncharovBW.cut_zero
#print axioms GoncharovBW.family_const
