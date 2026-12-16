import WindowMoments
import CenterScale

/-! Checking the moment field of a nonempty section in the count.
The transform estimates only have to cover the explicit conductor range. -/
noncomputable section
open Filter MeasureTheory NumberField Finset Real SingularProduct LocalEuler
open scoped Classical
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
namespace ArithmeticLocalization.Frequency
open Euler Reserved

variable {F : Type} [Field F] [NumberField F] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y}

/-- (24) and (25) enter as single-position estimates on the central
window. The number of free factors and the constants may vary with the
block. Only the resulting majorant M must be uniform. -/
structure BlockBounds (μ : Measure Y) (x : Draw F) (P : Ideal (𝓞 F) → Prop)
    (L M : ℝ) where
  m : ℕ
  A : ℝ
  C : ℝ
  H : ℝ
  g : Y → ℝ
  G : ℝ
  hc : 0 ≤ C
  hh : 0 ≤ H
  saving : A + 12 ≤ (m:ℝ)/5
  central : Transform μ {()} (fun _ => x.mass) m L A H
  hg : ∀ y, 0 ≤ g y
  hi : Integrable (fun y => (2*g y)^m) μ
  hg' : (∫ y, (2*g y)^m ∂μ) ≤ G
  approx : ∀ j, ∀ y ∈ central.W.U 0, ‖central.r () j y‖ ≤ g y + C * L^(-(1:ℝ)/5)
  pair : ∀ y ∈ central.W.U 0, ‖central.a () y * central.b () y‖ ≤ 1
  other : ∀ s : Finset (Units.Mode (𝓞 F)), (∀ ξ ∈ s, Units.Good P ξ) →
    ∃ w : Transform μ s (Units.primitiveMoment x.m x.w) m L A H,
      ∀ i ∈ s, ∀ j, ∀ y ∈ w.W.U 0, ‖w.r i j y‖ ≤ C * L^(-(1:ℝ)/5)
  majorant : H * (G + ((2*C)^m + 1)) ≤ M

omit [NumberField F] in
theorem moments {x : Draw F} {P Q : Ideal (𝓞 F) → Prop} {L M : ℝ}
    (hl : 1 ≤ L) (hp : ∀ f, Q f → P f) (b : BlockBounds μ x P L M) :
    Moments Q x M (M / L^12) := by
  refine ⟨(Reserved.main b.central hl b.hc b.hh b.saving b.g b.hg b.hi b.hg'
    b.approx b.pair).trans b.majorant, ?_⟩
  intro s hs
  obtain ⟨w,hw⟩ := b.other s fun ξ hξ => ⟨hp _ (hs ξ hξ).1, (hs ξ hξ).2⟩
  apply (Reserved.other w hl b.hc b.hh b.saving hw).trans
  have h₀ := b.hc
  have hg : 0 ≤ b.G := (integral_nonneg (fun y =>
    pow_nonneg (mul_nonneg (by norm_num) (b.hg y)) _)).trans b.hg'
  refine div_le_div_of_nonneg_right (le_trans ?_ b.majorant) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_trans
    (add_le_add (pow_le_pow_left₀ h₀ (by linarith : b.C ≤ 2*b.C) b.m) le_rfl)
    (le_add_of_nonneg_left hg)) b.hh

theorem valid_from_transforms (μ : Measure Y) {K : ℝ} (hk : 0 ≤ K) (J n : ℕ) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ d e, Allowed F J n X d e →
      support F e ⊆ primesUpTo F X →
      (Ideal.absNorm (Ideal.span {e.a*e.b*e.c}) : ℝ) ≤ X^(3*K) →
      ∀ (s : Section F) (M : ℝ),
      CenterFamily.Candidates ((log X)^B) s.V e.a e.b e.c →
      (s.V.Nonempty → ∀ x ∈ ({s.x,s.y,s.z} : Finset (Draw F)),
        Avoids x (primesUpTo F ((log X)^B) ∪ support F e) ∧
        Nonempty (BlockBounds μ x (InRange X K (rangeBound J n B)) (log X) M)) →
      s.Valid e B X M := by
  filter_upwards [conductor_range (F := F) hk J n B, tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X h hx d e ha hs hn s M hv hb
  refine ⟨hv, fun hne x hmem => ?_⟩
  obtain ⟨hu,⟨b⟩⟩ := hb hne x hmem
  exact ⟨hu, moments hx (h d e ha hs hn) b⟩

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.valid_from_transforms
