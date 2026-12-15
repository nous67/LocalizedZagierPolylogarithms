import ArcHeight
import FiberCount
import ImageBins

/-!
# Actual multiplicity of the image of a conductor packet

For a fixed target lift, the reduced conductor and the displacement
satisfy one joint bound. Dyadic packing counts the lifted image centers.
Every lift has at most N(D) source points. The region may be an arbitrary
subset of the packet and no branch of an inverse map is chosen measurably.
-/
noncomputable section
open NumberField Finset WeightFive.FourierCount TorusExact
open scoped Classical
namespace PacketHits
open ArcHeight
set_option maxHeartbeats 1300000

variable (F : Type) [Field F] [NumberField F] {Y x B : ℝ} {n : ℕ}
  {a : 𝓞 F} {J D : Ideal (𝓞 F)} {U : Set (UnitAddTorus (Axis F))}

theorem bound (hY : 0 < Y) (hx : 0 < x) (hB : 0 < B) (ha : a ≠ 0)
    (hJ : J ≠ ⊥) (hD : D ≠ ⊥) (hn : x ≤ 2^n)
    (hsize : ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F a)‖ ≤ B)
    (hU : ∀ α ∈ U, ∃ θ β, α = TorusBox.scaled (TraceCenter.center F θ) Y β ∧
      divisor F θ a = D ∧ reduced F θ a ≤ J ∧ size F θ β ≤ x) :
    HitTransport.Bound a U ((Ideal.absNorm D : ℝ) *
      ((Fintype.card (InfinitePlace F → Fin (n+1)) : ℝ) *
        (1 + ImageBins.constant F * (B/Y)^Module.finrank ℚ F *
          (x / Ideal.absNorm D)^2 / (Ideal.absNorm J : ℝ)))) := by
  let P := fun (θ : F) (β : Axis F → ℝ) =>
    divisor F θ a = D ∧ reduced F θ a ≤ J ∧ size F θ β ≤ x
  refine FiberCount.bound (Y := Y) ha hD P ?_ (fun _ _ h => h.1) ?_
  · intro α hα
    obtain ⟨θ,β,h₀,h₁⟩ := hU α hα
    exact ⟨θ,β,h₁,h₀⟩
  have hd : 1 ≤ (Ideal.absNorm D : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hD)
  have hd' := zero_lt_one.trans_le hd
  have ht : x / (Ideal.absNorm D : ℝ) ≤ 2^n := (div_le_self hx.le hd).trans hn
  intro y s hs
  refine ImageBins.bound F s J hJ ?_ (TraceLift.lift F y) (B/Y) (x / Ideal.absNorm D) n
    (div_nonneg hB.le hY.le) (div_pos hx hd') ht ?_
  · intro z hz
    obtain ⟨θ,β,⟨_,hj,_⟩,he,_⟩ := hs z hz
    rw [he]
    exact hj
  · intro z hz
    obtain ⟨θ,β,⟨he,_,hx'⟩,hc,hz'⟩ := hs z hz
    refine ⟨fun v => ‖TraceLift.lift F β v‖, ?_, ?_⟩
    · rw [hc, le_div_iff₀ hd', mul_comm _ (Ideal.absNorm D : ℝ)]
      rw [height_factor F θ a β, he] at hx'
      exact hx'
    · intro v
      rw [hz' v, sub_sub_cancel_left, norm_neg, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hY.le, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hsize v)
        (norm_nonneg _)) hY.le

end PacketHits
#print axioms PacketHits.bound
