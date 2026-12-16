import PrincipalWindow
import PrescribedPrimes

/-! From the individual transforms, window mean squares and inversion
to the two moment bounds used by the common-period estimate. -/
noncomputable section
open MeasureTheory Filter Finset Real NumberField
open scoped Classical
set_option maxHeartbeats 2600000
namespace ArithmeticLocalization.Reserved
variable {Y I : Type*} [MeasurableSpace Y] {μ : Measure Y} {s : Finset I}

/-- The central window and countably many disjoint outer windows can
be different for different finite sets of characters. -/
structure Transform (μ : Measure Y) (s : Finset I) (coeff : I → ℂ)
    (m : ℕ) (L A M : ℝ) where
  a : I → Y → ℂ
  b : I → Y → ℂ
  K : Y → ℂ
  r : I → Fin m → Y → ℂ
  W : Windows μ s a b (L^A)
  t : ℕ → ℝ
  int : ∀ i ∈ s, Integrable (fun x => K x * (a i x * b i x) * ∏ j, r i j x) μ
  inv : ∀ i ∈ s, coeff i = ∫ x, K x * (a i x * b i x) * ∏ j, r i j x ∂μ
  central : ∀ x ∈ W.U 0, ‖K x‖ ≤ M
  unit : ∀ i ∈ s, ∀ j x, ‖r i j x‖ ≤ 1
  nonneg : ∀ k, 0 ≤ t k
  sum : Summable t
  tail : ∀ k ≠ 0, ∀ x ∈ W.U k, ‖K x‖ ≤ M * t k
  cost : (∑' k, t k) ≤ L^(-(m:ℝ)/5)

variable {m : ℕ} {L A M C G : ℝ}

theorem other {z : I → ℂ} (w : Transform μ s z m L A M)
    (hl : 1 ≤ L) (hc : 0 ≤ C) (hm : 0 ≤ M) (h : A + 12 ≤ (m:ℝ)/5)
    (small : ∀ i ∈ s, ∀ j, ∀ x ∈ w.W.U 0, ‖w.r i j x‖ ≤ C * L^(-(1:ℝ)/5)) :
    (∑ i ∈ s, ‖z i‖) ≤ M * (C^m + 1) / L^12 := by
  have h₀ : 0 < L := zero_lt_one.trans_le hl
  have hu := products w.W z w.K w.r w.int w.inv hm (by positivity) w.central small
    w.unit w.t w.nonneg w.sum w.tail
  rw [Fintype.card_fin] at hu
  exact hu.trans (exponents hl hc hm (by positivity) le_rfl w.cost h)

theorem main {z : ℂ} (w : Transform μ {()} (fun _ => z) m L A M)
    (hl : 1 ≤ L) (hc : 0 ≤ C) (hm : 0 ≤ M) (h : A + 12 ≤ (m:ℝ)/5)
    (g : Y → ℝ) (hg : ∀ x, 0 ≤ g x) (hi : Integrable (fun x => (2*g x)^m) μ)
    (hb : (∫ x, (2*g x)^m ∂μ) ≤ G)
    (small : ∀ j, ∀ x ∈ w.W.U 0, ‖w.r () j x‖ ≤ g x + C * L^(-(1:ℝ)/5))
    (pair : ∀ x ∈ w.W.U 0, ‖w.a () x * w.b () x‖ ≤ 1) :
    ‖z‖ ≤ M * (G + ((2*C)^m + 1)) := by
  have h₀ : 0 < L := zero_lt_one.trans_le hl
  have hu := principal w.W z w.K (w.r ()) (w.int () (mem_singleton_self _))
    (w.inv () (mem_singleton_self _)) hm (by positivity) w.central g hg
    (by rwa [Fintype.card_fin]) small pair (w.unit () (mem_singleton_self _))
    w.t w.nonneg w.sum w.tail
  rw [Fintype.card_fin, ← mul_assoc 2 C] at hu
  rw [mul_add]
  refine hu.trans (add_le_add (mul_le_mul_of_nonneg_left hb hm) ?_)
  exact (exponents hl (by positivity : 0 ≤ 2*C) hm (by positivity) le_rfl w.cost h).trans
    (div_le_self (by positivity) (one_le_pow₀ hl))

end ArithmeticLocalization.Reserved
#print axioms ArithmeticLocalization.Reserved.main
#print axioms ArithmeticLocalization.Reserved.other
