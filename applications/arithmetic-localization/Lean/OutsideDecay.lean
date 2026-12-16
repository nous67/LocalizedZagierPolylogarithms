import OutsideCover

/-! Uniform minor-arc decay from the §6 grouping estimates, allowing
an arbitrary positive coefficient scale Z. It disappears from the bound. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

open WeightFive.FourierCount TorusCharacter TorusSum MeasureTheory Filter Topology


open Real ArcAssembly

namespace Trial
variable (p : Trial F)

def Grouped (X Δ J B : ℝ) : Prop :=
  ∃ Z : ℝ, 0 < Z ∧ ∃ c : p.Cover X Z ((log X)^Δ) ((log X)^B),
    (Fintype.card c.ι : ℝ) ≤ (log X)^J

theorem power_bound {L Δ J B : ℝ} (hl : 1 ≤ L) (hb : 3*Δ + 2*J + 4 ≤ B) :
    L^J * √((L^Δ)^3 / L^B) ≤ L^(-(2:ℝ)) := by
  have h : 0 < L := zero_lt_one.trans_le hl
  have hz : √((L^Δ)^3 / L^B) ≤ L^(-J-2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [← Real.rpow_mul_natCast h.le, ← Real.rpow_mul_natCast h.le,
      ← Real.rpow_sub h]
    apply Real.rpow_le_rpow_of_exponent_le hl
    push_cast
    linarith
  refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ L^J)).trans_eq ?_
  rw [← Real.rpow_add h]
  congr 1
  ring

def loss (Δ X : ℝ) := (log X)^Δ / √X + (log X)^(-(2:ℝ))

theorem loss_zero (Δ : ℝ) : Tendsto (loss Δ) atTop (𝓝 0) := by
  have h₁ := (isLittleO_log_rpow_rpow_atTop Δ
    (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have h₂ := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp tendsto_log_atTop
  unfold loss
  simpa only [Real.sqrt_eq_rpow, Function.comp_def, zero_add] using h₁.add h₂

theorem outside_decay {X Δ J B : ℝ} (hx : 0 < X) (hl : 1 ≤ log X)
    (hb : 3*Δ + 2*J + 4 ≤ B) (h : p.a.Regular) (hg : p.Grouped X Δ J B) :
    ‖p.outside‖ ≤ loss Δ X := by
  obtain ⟨Z,hZ,c,hc⟩ := hg
  have hp := zero_lt_one.trans_le hl
  refine (p.outside_bound h hx hZ (by positivity) (by positivity) c).trans ?_
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hc (sqrt_nonneg _)).trans
    (power_bound hl hb))

theorem outside_zero {ι : Type*} {l : Filter ι} {X : ι → ℝ} {p : ι → Trial F}
    {Δ J B : ℝ} (hX : Tendsto X l atTop) (hb : 3*Δ + 2*J + 4 ≤ B)
    (h : ∀ᶠ i in l, (p i).a.Regular) (hg : ∀ᶠ i in l, (p i).Grouped (X i) Δ J B) :
    Tendsto (fun i => (p i).outside) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((loss_zero Δ).comp hX)
  filter_upwards [h, hg, hX.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp hX).eventually (eventually_ge_atTop 1)] with i h₁ h₂ hx hl
  exact (p i).outside_decay hx hl hb h₁ h₂

end Trial
end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.Trial.outside_zero
