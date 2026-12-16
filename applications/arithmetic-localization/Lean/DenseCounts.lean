import BernsteinCount
import Mathlib

/-! The positive mass argument after (27). The approximating tests
need only form a multiplicatively closed separating family containing 1.
No estimate for a general continuous test is assumed. -/
noncomputable section
open Filter Topology BernsteinCount
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Density

variable {ι Z : Type*} [TopologicalSpace Z]
    {l : Filter ι} {A B : ι → C(Z,ℝ) →ₗ[ℝ] ℝ}

def Converges (l : Filter ι) (A B : ι → C(Z,ℝ) →ₗ[ℝ] ℝ) (f : C(Z,ℝ)) :=
  Tendsto (fun i => A i f - B i f) l (𝓝 0)

theorem linear {S : Submonoid C(Z,ℝ)} (hs : ∀ f ∈ S, Converges l A B f)
    {f : C(Z,ℝ)} (hf : f ∈ Algebra.adjoin ℝ (S : Set C(Z,ℝ))) : Converges l A B f := by
  change f ∈ (Algebra.adjoin ℝ (S : Set C(Z,ℝ))).toSubmodule at hf
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact hs _ hg
  | zero => simpa [Converges] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := l))
  | add f g _ _ h k =>
    unfold Converges at *
    simpa only [map_add, add_sub_add_comm, zero_add] using h.add k
  | smul r f _ h =>
    unfold Converges at *
    simpa only [map_smul, smul_eq_mul, mul_sub, mul_zero] using h.const_mul r

variable [CompactSpace Z]

theorem extend {S : Submonoid C(Z,ℝ)} (hs : ∀ f ∈ S, Converges l A B f)
    (sep : (Algebra.adjoin ℝ (S : Set C(Z,ℝ))).SeparatesPoints)
    (ha : ∀ᶠ i in l, Positive (A i)) (hb : ∀ᶠ i in l, Positive (B i))
    {K : ℝ} (hk : 0 ≤ K) (hm : ∀ᶠ i in l, B i 1 ≤ K) (f : C(Z,ℝ)) :
    Converges l A B f := by
  have mass : ∀ᶠ i in l, A i 1 ≤ K + 1 := by
    have h₁ := hs 1 S.one_mem
    filter_upwards [hm, h₁.eventually (ge_mem_nhds zero_lt_one)] with i hi hj
    linarith
  let D := Algebra.adjoin ℝ (S : Set C(Z,ℝ))
  have hf : f ∈ closure (D : Set C(Z,ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe,
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints D sep]
    trivial
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε/2) / (K + 1 + K)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hf δ hd
  have small (z : Z) : |f z - g z| ≤ δ := by
    rw [dist_eq_norm] at hfg
    simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
      ((f-g).norm_coe_le_norm z).trans hfg.le
  have hg' := linear hs hg
  filter_upwards [ha,hb,hm,mass, Metric.tendsto_nhds.mp hg' (ε/2) (by positivity)]
    with i hi hj h₁ h₂ h₃
  rw [dist_zero_right, Real.norm_eq_abs] at h₃ ⊢
  have h₄ := (positive_error (A i) hi f g small).trans (mul_le_mul_of_nonneg_left h₂ hd.le)
  have h₅ := (positive_error (B i) hj f g small).trans (mul_le_mul_of_nonneg_left h₁ hd.le)
  have he : δ * (K + 1 + K) = ε/2 := div_mul_cancel₀ _ (by positivity)
  rw [abs_le] at h₄ h₅
  rw [abs_lt] at h₃ ⊢
  constructor <;> linarith

end ArithmeticLocalization.Density
#print axioms ArithmeticLocalization.Density.extend
