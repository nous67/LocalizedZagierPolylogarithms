import OutsideEnergy
import FiberCount
import TraceSeparation
import ArcHeight

/-! Uniqueness of the lifted image used in (31). Use the product
height at both offsets and the exact norm of the multiplier. -/
noncomputable section
open NumberField Finset WeightFive.FourierCount TorusMultiply TraceCenter
open scoped Classical
set_option maxHeartbeats 2100000
namespace ArithmeticLocalization.Frequency.Lifts
variable {F : Type} [Field F] [NumberField F] {A : 𝓞 F} {Y H : ℝ}
    {β γ : Space F} {u v : F}

def norm (A : 𝓞 F) : ℝ := Ideal.absNorm (Ideal.span {A})

theorem diff (z w : ℂ) :
    ‖w-z‖ ≤ 2 * max 1 ‖z‖ * max 1 ‖w‖ := by
  have ha := le_max_left (1:ℝ) ‖z‖
  have hb := le_max_left (1:ℝ) ‖w‖
  refine (norm_sub_le w z).trans ?_
  have h₁ := (le_max_right (1:ℝ) ‖w‖).trans
    (le_mul_of_one_le_left (zero_le_one.trans hb) ha)
  have h₂ := (le_max_right (1:ℝ) ‖z‖).trans
    (le_mul_of_one_le_right (zero_le_one.trans ha) hb)
  linarith

theorem upper (hy : 0 < Y) (y : Space F)
    (hu : ∀ w : InfinitePlace F, w.embedding u = TraceLift.lift F y w -
      w.embedding (algebraMap (𝓞 F) F A) * TraceLift.lift F β w / (Y:ℂ))
    (hv : ∀ w : InfinitePlace F, w.embedding v = TraceLift.lift F y w -
      w.embedding (algebraMap (𝓞 F) F A) * TraceLift.lift F γ w / (Y:ℂ)) :
    (∏ w : InfinitePlace F, ‖w.embedding u - w.embedding v‖ ^ w.mult) ≤
      (2/Y)^Module.finrank ℚ F * norm A * ArcHeight.volume F β * ArcHeight.volume F γ := by
  rw [norm, IdealPacking.norm_eq, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum,
    ArcHeight.volume, ArcHeight.volume, ← prod_mul_distrib, ← prod_mul_distrib,
    ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => by positivity)
  intro w _
  rw [hu, hv, sub_sub_sub_cancel_left, ← sub_div, ← mul_sub, norm_div, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hy.le, ← mul_pow, ← mul_pow, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (diff _ _) (norm_nonneg _))
    hy.le).trans_eq (by ring)

def level (θ : F) := TorusExact.conductor (center F θ)

theorem le_image (θ : F) (hu : center F u = multiply A (center F θ)) :
    level θ ≤ TorusExact.conductor (center F u) := by
  rw [hu]
  exact Ideal.dvd_iff_le.mp ⟨_, by
    rw [mul_comm]
    exact TorusMultiply.factor A (TraceCenter.nonzero F θ)⟩

theorem unique (hy : 0 < Y) (hh : 0 ≤ H)
    (gap : (2/Y)^Module.finrank ℚ F * norm A * H^2 < TraceSeparation.constant F)
    (y : Space F) {P : F → Space F → Prop}
    (bound : ∀ θ β, P θ β → ArcHeight.size F θ β ≤ H)
    (hu : FiberCount.Admissible A Y P y u) (hv : FiberCount.Admissible A Y P y v) :
    u = v := by
  obtain ⟨θ,β,hβ,he,h₁⟩ := hu
  obtain ⟨φ,γ,hγ,hf,h₂⟩ := hv
  by_contra hne
  have hn (x : F) := TraceCenter.nonzero F x
  have hlow := TraceSeparation.ratio F (hn θ) (hn φ) (le_image θ he) (le_image φ hf) hne
  have hp : (1:ℝ) ≤ Ideal.absNorm (level θ ⊔ level φ) := by
    have hz : level θ ⊔ level φ ≠ ⊥ := ne_bot_of_le_ne_bot (hn θ) le_sup_left
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hz)
  have h₀ (x : F) (b : Space F) := zero_le_one.trans (ArcHeight.size_one F x b)
  have hβ₀ := zero_le_one.trans (ArcHeight.volume_one F β)
  have hγ₀ := zero_le_one.trans (ArcHeight.volume_one F γ)
  apply gap.not_ge
  refine hlow.trans ((mul_le_mul (upper hy y h₁ h₂) (div_le_self (by positivity) hp)
    (by positivity) (by unfold norm; positivity)).trans ?_)
  calc
    _ = (2/Y)^Module.finrank ℚ F * norm A * (ArcHeight.size F θ β * ArcHeight.size F φ γ) := by
      unfold ArcHeight.size
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul (bound _ _ hβ) (bound _ _ hγ) (h₀ φ γ) hh).trans_eq (sq H).symm)
      (by unfold norm; positivity)

end ArithmeticLocalization.Frequency.Lifts
#print axioms ArithmeticLocalization.Frequency.Lifts.unique
