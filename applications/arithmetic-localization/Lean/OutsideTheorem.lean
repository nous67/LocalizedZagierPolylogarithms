import TrialFromPositions

/-! Section 6 at the original T and Y, uniform over all choices of
admissible triples, candidate laws, assignments, prescriptions and
bounded product tests. No Fourier estimates are required from §7. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F : Type} [Field F] [NumberField F]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}
open WeightFive.FourierCount
variable {m : ℕ} {g : S → Axis F → ℝ}
open Condition Factors
variable {r n K J : ℕ} {d : MainData.Coeff F} {H B : ℝ}

open Lifts
namespace Experiment

theorem loss_nonneg (r : ℕ) [NeZero r] : 0 ≤ loss (Slot r) := by
  have hn : (1:ℝ) ≤ Fintype.card (Slot r) := by exact_mod_cast Fintype.card_pos
  unfold loss correction
  linarith [Real.log_nonneg hn]

theorem outside (F : Type) [Field F] [NumberField F] {D Δ : ℝ} [NeZero r] (hD : 0 ≤ D)
    (hb : 1 ≤ b) (hK : D + 2*n + 3 ≤ (K:ℝ)) (hr : 100*K ≤ r)
    (hΔ : (r:ℝ)*loss (Slot r)+1 ≤ Δ) (hB : 0 < B) (hcut : 3*Δ + 2*exponent J n + 4 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ (T : ℝ), 0 < T → T^Module.finrank ℚ F = inflated X →
      let H := X^(D/Module.finrank ℚ F)
      ∀ d : MainData.Coeff F, (Euler.support F d).card ≤ J →
      Euler.support F d ⊆ primesUpTo F X → TripleBox d b H →
      ∀ e : Experiment d b X T r, Fintype.card e.Positions ≤ 2*n →
      ∀ f : Slot r → e.S → ℝ, (∀ i x, |f i x| ≤ 1) →
      let p := e.trial H B f
      p.a.Regular ∧ ‖p.outside‖ ≤ Trial.loss Δ X := by
  have h₁ := scales (d := Module.finrank ℚ F) Module.finrank_pos hD hb hK hr
  have h₂ := section_six F K r J n (one_le_pow₀ (n := 2*n+1) hb) (loss_nonneg r) hΔ hB.le
  filter_upwards [h₁,h₂,eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hs hu hx hl T ht he H d hj ha hd e hc f hf p
  obtain ⟨hreg,hgroup⟩ := hu p d T (e.blocks B (hs T ht he) hc hd hf).some
    (e.support hx hc hj ha).some
  exact ⟨hreg,p.outside_decay hx hl hcut hreg hgroup⟩

/-- Identify the estimated discrete count with the prescribed
conditional expectation of the actual independent observations. -/
theorem identify [NeZero r] (e : Experiment d b X T r) {Z : Type*} [TopologicalSpace Z]
    (H B : ℝ) (hH : 0 < H)
    (pt : (e.block 0).ι → (e.block 1).ι → (e.block 2).ι → Z)
    (f : Slot r → e.S → ℝ) (φ : C(Z,ℝ))
    (hφ : ∀ (i : ↥(e.block 0).event) (j : ↥(e.block 1).event) (k : ↥(e.block 2).event), φ (pt i.val j.val k.val) = e.mask f 0 i * e.mask f 1 j * e.mask f 2 k) :
    ((e.data H B hH pt).count φ : ℂ) = (e.trial H B f).count := by
  let t : (e.data H B hH pt).ProductTest φ := ⟨e.mask f 0,e.mask f 1,e.mask f 2,hφ⟩
  exact (e.data H B hH pt).expand t

end Experiment

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.Experiment.outside
#print axioms ArithmeticLocalization.Assignment.Experiment.identify
