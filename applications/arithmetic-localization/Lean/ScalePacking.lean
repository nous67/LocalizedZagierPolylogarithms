import ArcHeight

/-! Packing on the scale Y of the conditional count. The two factors
need not have lengths that are powers of the same parameter. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount TraceCenter
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Inverse
variable {F : Type} [Field F] [NumberField F]

open ArcHeight TraceLift

theorem weighted {Y V R U : ℝ} (hy : 0 < Y) (hr : 0 < R)
    (hv : 0 < V) (hu : 0 < U)
    (u : Axis F → ℝ) (θ : F) (A : 𝓞 F) (s : Finset (𝓞 F))
    (l : 𝓞 F → F) (δ : 𝓞 F → ℝ) {M : ℕ} (hM : Module.finrank ℚ F < M)
    (ha : ∀ v : InfinitePlace F, 0 < ‖v.embedding (algebraMap (𝓞 F) F A)‖ ∧
      Y * width F ≤ ‖v.embedding (algebraMap (𝓞 F) F A)‖ * (R * V * U))
    (hw : ∀ w ∈ s, w ≠ 0) (hd : ∀ w, 0 ≤ δ w)
    (hsize : ∀ w ∈ s, ∀ v : InfinitePlace F,
      ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ R * V)
    (hs : ∀ w ∈ s, l w / algebraMap (𝓞 F) F w = algebraMap (𝓞 F) F A * θ)
    (hi : ∀ w ∈ s, algebraMap (𝓞 F) F w * (algebraMap (𝓞 F) F A * θ) ∈ SlopeCount.dual F)
    (he : ∀ w, ∀ v : InfinitePlace F,
      ‖v.embedding (l w) - v.embedding (algebraMap (𝓞 F) F A) * lift F u v *
          v.embedding (algebraMap (𝓞 F) F w)‖ ≤ width F * δ w) :
    let β := Y • (u - coord F θ)
    (∑ w ∈ s, (3/(1+U*δ w))^M) ≤
      (2 * 3^M * 8^Module.finrank ℚ F) * (R*V)^Module.finrank ℚ F /
        ((Ideal.absNorm (reduced F θ A):ℝ) * volume F β) := by
  intro β
  refine SlopePacking.bound _ (reduced_ne F θ A) s (by positivity : 0 < R*V)
    (fun v => ‖lift F β v‖) (fun w => U * δ w) hM
    (fun w h => (mem_reduced F θ A w).mpr (hi w h)) hw
    (fun w _ => mul_nonneg hu.le (hd w)) hsize ?_
  intro w h v
  have h₀ := he w v
  rw [local_error F u θ A w _ (hw w h) (hs w h) v] at h₀
  dsimp only [β]
  rw [rescale,norm_mul,Complex.norm_real,Real.norm_of_nonneg hy.le]
  apply (mul_le_mul_iff_right₀ (ha v).1).mp
  refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h₀ hy.le).trans ?_)
  rw [← mul_assoc Y]
  exact (mul_le_mul_of_nonneg_right (ha v).2 (hd w)).trans_eq (by ring)

end ArithmeticLocalization.Frequency.Inverse
#print axioms ArithmeticLocalization.Frequency.Inverse.weighted
