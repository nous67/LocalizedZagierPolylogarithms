import TraceCenter
import TraceLower
import SlopePacking
import ChordLift

/-!
# From an inverse-different slope to the pointwise conductor bound

The displacement is in the dual coordinates of the very same boxes
as in MajorArc. Its height is anisotropic at the infinite places.
-/
noncomputable section
open NumberField WeightFive.FourierCount TorusExact Finset Filter Real
open scoped Classical
namespace ArcHeight
open TraceCenter TraceLift
variable (F : Type) [Field F] [NumberField F]
set_option maxHeartbeats 1800000

def volume (β : Axis F → ℝ) :=
  ∏ v : InfinitePlace F, (max 1 ‖lift F β v‖)^v.mult

def size (θ : F) (β : Axis F → ℝ) :=
  (Ideal.absNorm (conductor (center F θ)) : ℝ) * volume F β

def reduced (θ : F) (a : 𝓞 F) := conductor (TorusMultiply.multiply a (center F θ))

def divisor (θ : F) (a : 𝓞 F) := conductor (center F θ) ⊔ Ideal.span {a}

theorem volume_one (β : Axis F → ℝ) : 1 ≤ volume F β :=
  by
    simpa using (prod_le_prod (s:=univ) (f:=fun _ : InfinitePlace F => (1:ℝ))
      (g:=fun v : InfinitePlace F => (max 1 ‖lift F β v‖)^v.mult)
      (fun _ _ => zero_le_one) (fun _ _ => one_le_pow₀ (le_max_left _ _)) :
      (∏ _ : InfinitePlace F, (1:ℝ)) ≤ volume F β)

theorem size_one (θ : F) (β : Axis F → ℝ) : 1 ≤ size F θ β := by
  apply one_le_mul_of_one_le_of_one_le _ (volume_one F β)
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
    (mt Ideal.absNorm_eq_zero_iff.mp (nonzero F θ)))

theorem height_factor (θ : F) (a : 𝓞 F) (β : Axis F → ℝ) :
    size F θ β = (Ideal.absNorm (divisor F θ a) : ℝ) *
      ((Ideal.absNorm (reduced F θ a) : ℝ) * volume F β) := by
  unfold size
  conv_lhs => rw [TorusMultiply.factor a (nonzero F θ),map_mul,Nat.cast_mul,mul_assoc]
  rfl

theorem reduced_ne (θ : F) (a : 𝓞 F) : reduced F θ a ≠ ⊥ := by
  intro hz
  have he := TorusMultiply.factor a (nonzero F θ)
  rw [show conductor (TorusMultiply.multiply a (center F θ)) = ⊥ from hz, show (⊥ : Ideal (𝓞 F)) = 0 from rfl, mul_zero] at he
  exact nonzero F θ he

theorem lift_le (β : Axis F → ℝ) : ‖lift F β‖ ≤ volume F β := by
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans (volume_one F β))).mpr
  intro v
  refine (le_max_right (1:ℝ) ‖lift F β v‖).trans
    ((le_self_pow₀ (le_max_left _ _) (show 0 < v.mult from InfinitePlace.mult_pos).ne').trans ?_)
  let f := fun i : InfinitePlace F => (max 1 ‖lift F β i‖)^i.mult
  have hrest : 1 ≤ ∏ i ∈ univ.erase v, f i := by
    simpa using (prod_le_prod (s:=univ.erase v) (f:=fun _ => (1:ℝ))
      (g:=f) (fun _ _ => zero_le_one) (fun _ _ => one_le_pow₀ (le_max_left _ _)))
  change f v ≤ ∏ i, f i
  rw [← mul_prod_erase _ f (mem_univ v)]
  exact le_mul_of_one_le_right (by unfold f; positivity) hrest

theorem norm_le (β : Axis F → ℝ) : ‖β‖ ≤ lowerWidth F * volume F β :=
  (lower F β).trans (mul_le_mul_of_nonneg_left (lift_le F β) (lowerWidth_nonneg F))

theorem rescale (Y : ℝ) (u : Axis F → ℝ) (θ : F) (v : InfinitePlace F) :
    lift F (Y • (u - coord F θ)) v = (Y : ℂ) * (lift F u v - v.embedding θ) := by
  rw [← TraceLift.eval F θ v]
  simp only [TraceLift.lift,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Complex.ofReal_mul,
    Complex.ofReal_sub,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold coord TraceCenter.pairing
  ring

/-- Keep the individual defect, rather than its upper cutoff, after the
common-slope argument. This is what supplies decay at every place. -/
theorem local_error (u : Axis F → ℝ) (θ : F) (A w : 𝓞 F) (z : F)
    (hw : w ≠ 0) (hs : z / algebraMap (𝓞 F) F w = algebraMap (𝓞 F) F A * θ)
    (v : InfinitePlace F) :
    ‖v.embedding z - v.embedding (algebraMap (𝓞 F) F A) * lift F u v *
          v.embedding (algebraMap (𝓞 F) F w)‖ =
       ‖v.embedding (algebraMap (𝓞 F) F A)‖ * ‖lift F u v - v.embedding θ‖ *
          ‖v.embedding (algebraMap (𝓞 F) F w)‖ := by
  have hw' := (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hw
  rw [(div_eq_iff hw').mp hs,map_mul,map_mul,← norm_mul,← norm_mul, norm_sub_rev]
  congr 1
  ring

theorem scaled_error {a b c W H U D R : ℝ} {s n m : ℕ}
    (hc : 0 < c) (hH : 0 < H) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (ha : c * H^s ≤ a) (hR : W ≤ c * R) (hu : H^n ≤ U)
    (he : a * b ≤ W * D) :
    H^(s+n+m) * b ≤ R * H^m * (U * D) := by
  have h := (mul_le_mul_of_nonneg_right ha hb).trans
    (he.trans (mul_le_mul_of_nonneg_right hR hD))
  have hb' : H^s * b ≤ R * D := by
    rw [mul_assoc,mul_assoc] at h
    exact le_of_mul_le_mul_left h hc
  calc
    _ = H^m * H^n * (H^s * b) := by rw [pow_add,pow_add]; ring
    _ ≤ H^m * U * (R * D) := mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) hb' (by positivity) (mul_nonneg (by positivity) ((pow_nonneg hH.le _).trans hu))
    _ = _ := by ring

theorem pack (u : Axis F → ℝ) (θ : F) (A : 𝓞 F) (s : Finset (𝓞 F))
    (l : 𝓞 F → F) (δ : 𝓞 F → ℝ) {H c R U : ℝ} {g n m M : ℕ}
    (hM : Module.finrank ℚ F < M) (hc : 0 < c) (hH : 0 < H) (hR : 0 < R)
    (hW : width F ≤ c * R) (hu : H^n ≤ U)
    (hA : ∀ v : InfinitePlace F, c * H^g ≤ ‖v.embedding (algebraMap (𝓞 F) F A)‖)
    (hw : ∀ w ∈ s, w ≠ 0) (hd : ∀ w, 0 ≤ δ w)
    (hsize : ∀ w ∈ s, ∀ v : InfinitePlace F,
      ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ R * H^m)
    (hs : ∀ w ∈ s, l w / algebraMap (𝓞 F) F w = algebraMap (𝓞 F) F A * θ)
    (hi : ∀ w ∈ s, algebraMap (𝓞 F) F w * (algebraMap (𝓞 F) F A * θ) ∈ SlopeCount.dual F)
    (he : ∀ w, ∀ v : InfinitePlace F,
      ‖v.embedding (l w) - v.embedding (algebraMap (𝓞 F) F A) * lift F u v *
          v.embedding (algebraMap (𝓞 F) F w)‖ ≤ width F * δ w) :
    let β := H^(g+n+m) • (u - coord F θ)
    (∑ w ∈ s, (3/(1+U*δ w))^M) ≤
      (2 * 3^M * 8^Module.finrank ℚ F) * (R*H^m)^Module.finrank ℚ F /
        ((Ideal.absNorm (reduced F θ A):ℝ) * volume F β) := by
  intro β
  have hU : 0 ≤ U := (pow_nonneg hH.le _).trans hu
  refine SlopePacking.bound _ (reduced_ne F θ A) s (by positivity : 0 < R*H^m)
    (fun v => ‖lift F β v‖) (fun w => U * δ w) hM
    (fun w h => (mem_reduced F θ A w).mpr (hi w h)) hw
    (fun w _ => mul_nonneg hU (hd w)) hsize ?_
  intro w h v
  have h₀ := he w v
  rw [local_error F u θ A w _ (hw w h) (hs w h) v, mul_assoc] at h₀
  dsimp only [β]
  rw [rescale,norm_mul,Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact scaled_error hc hH (by positivity) (hd w) (hA v) hW hu h₀

end ArcHeight
#print axioms ArcHeight.volume_one
#print axioms ArcHeight.size_one
#print axioms ArcHeight.height_factor
#print axioms ArcHeight.reduced_ne
#print axioms ArcHeight.lift_le
#print axioms ArcHeight.norm_le
#print axioms ArcHeight.rescale
#print axioms ArcHeight.local_error
#print axioms ArcHeight.scaled_error
#print axioms ArcHeight.pack
