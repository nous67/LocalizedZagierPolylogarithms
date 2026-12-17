import IncidenceEnergy

/-! A simultaneous discrepancy estimate for complex tests on all
positions. In particular a single assignment handles many characters
and many boxes at once. -/

noncomputable section
open Finset Real Function
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
variable {P C : Type} [Fintype P] [DecidableEq P] [Fintype C] [Nonempty C]

open ColorVariance
variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq C] {M D H V ε : ℝ}

def kept (S : X → Finset P) (w : X → ℝ) (c : P → C) (i : C) (x : X) :=
  w x * multiplier i (S x) c

def eval (w : X → ℝ) (f : X → ℂ) := ∑ x, (w x : ℂ) * f x

omit [Nonempty C] [Fintype X] in
theorem bounds (S : X → Finset P) (w : X → ℝ) (c : P → C) (i : C)
    (hw : ∀ x, 0 ≤ w x) (hm : ∀ x, (Fintype.card C : ℝ)^(S x).card ≤ M) (x : X) :
    0 ≤ kept S w c i x ∧ kept S w c i x ≤ w x * M := by
  rw [kept,multiplier_eq]
  have hm' : 0 ≤ M := le_trans (by positivity) (hm x)
  have hx := hw x
  split
  · exact ⟨by positivity, mul_le_mul_of_nonneg_left (hm x) hx⟩
  · exact ⟨by simp, by rw [mul_zero]; positivity⟩

theorem complex_tests (S : X → Finset P) (w : X → ℝ) (i : J → C) (f : J → X → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hs : ∀ x, ((S x).card:ℝ) ≤ D)
    (hh : ∀ p, incidence S w p ≤ H) (hn : 0 ≤ H)
    (hm : ∀ x, (Fintype.card C : ℝ)^(S x).card ≤ M) (hm' : 0 ≤ M)
    (hv : M^2 * H * D * ∑ x, w x ≤ V) (hp : 0 < V)
    (hf : ∀ j x, ‖f j x‖ ≤ 1) (he : 0 < ε)
    (hN : 4 * (Fintype.card J : ℝ) < exp (ε^2/(8*V))) :
    ∃ c, ∀ j, ‖eval (kept S w c (i j)) (f j) - eval w (f j)‖ < ε := by
  let a (j : J × Bool) (x : X) := w x *
    if j.2 then (f j.1 x).re else (f j.1 x).im
  have ha (j : J × Bool) (x : X) : |a j x| ≤ w x := by
    unfold a
    rw [abs_mul, abs_of_nonneg (hw x)]
    apply mul_le_of_le_one_right (hw x)
    split
    · exact (Complex.abs_re_le_norm _).trans (hf _ _)
    · exact (Complex.abs_im_le_norm _).trans (hf _ _)
  have hN' : 2 * (Fintype.card (J × Bool) : ℝ) < exp ((ε/2)^2/(2*V)) := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
      show (ε/2)^2/(2*V) = ε^2/(8*V) by ring,
      show 2 * ((Fintype.card J:ℝ) * 2) = 4 * Fintype.card J by ring]
    exact hN
  obtain ⟨c,hc⟩ := real_tests S w (fun j => i j.1) a hw hs hh hn hm hm' hv hp ha
    (half_pos he) hN'
  refine ⟨c,fun j => ?_⟩
  have hr := hc (j,true)
  have hi := hc (j,false)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have heq := add_lt_add hr hi
  rw [add_halves] at heq
  simpa [eval,kept,statistic,a,Complex.re_sum,Complex.im_sum,
    mul_assoc,mul_left_comm,mul_comm] using heq

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.complex_tests
