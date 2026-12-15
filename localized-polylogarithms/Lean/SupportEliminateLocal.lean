import SupportElimination
import SupportDifferenceLocal
import SupportPolynomialFiber
import SupportInductionRep

/-!
# Polynomial extension between two difference transfers

First isolate a maximal support with compensated shifts. On fixing
that support, the resulting row is a polynomial in the other labels.
The fiber hypothesis removes the equation restriction. Only then may the
second transfer discard the compensation and move the totals.
-/
noncomputable section
open Finset Filter Metric DirectLabels SlicePools SupportTensor SupportDifference
open scoped Classical Topology
namespace SupportElimination
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 3900

variable {C I D J : Type} [Fintype C] [Fintype I] [Fintype D] [Fintype J]
  [DecidableEq C] [DecidableEq I] {m : ℕ} {G : Groups C m} {e : I ↪ C}
  {T : Finset I} (p : Plan G e T) (w : Space I D → J → ℝ) (ok : Space I D → Prop)
  {r : ℝ} (s : Finset (Finset I)) (f : Finset I → J → Space I D → ℝ)
  (hs : ∀ U ∈ s, U.card ≤ T.card) (ht : T ∈ s)
  (he : ∀ x ∈ ball 0 r, ok x → (∑ j, w x j * (∑ U ∈ s, f U j x)) = 0)

open SupportInduction

omit [DecidableEq I] in
theorem room {r : ℝ} (hr : 1/2 < r) (n : ℕ) (x : Space I D) (hx : x ∈ ball 0 r) :
    ∀ᶠ q : Space I D × Space I D in 𝓝 (x,0), max ‖q.1‖ (1/2) + (n:ℝ) * ‖q.2‖ < r := by
  have h : Continuous (fun q : Space I D × Space I D => max ‖q.1‖ (1/2) + (n:ℝ)*‖q.2‖) :=
    (continuous_fst.norm.max continuous_const).add (continuous_const.mul continuous_snd.norm)
  refine (h.tendsto (x,0)).eventually (p := fun t => t < r) ?_
  exact gt_mem_nhds (by simpa only [norm_zero,mul_zero,add_zero] using max_lt (mem_ball_zero_iff.mp hx) hr)

variable (hw : Stable G e w ok) (hp : ∀ U j, Piece U r (f U j))
  (hfib : PolynomialFiber T w ok) (hr : 1/2 < r) (hr' : r ≤ 1)

include p hs ht he hw hfib hr hr' hp in
theorem eliminate (j : J) :
    ∃ M : ℕ, ∀ x ∈ ball 0 r, ∀ᶠ q : Space I D × Space I D in 𝓝 (x,0),
      product (pureMoves T q.2 (M+1)) (f T j) q.1 = 0 := by
  obtain ⟨d,hd⟩ := uniform_degree f hp
  apply pure_local p d (f T j) (hd T j) (by linarith : 0 < r)
  intro x hx
  filter_upwards [room hr (T.card * order T d) x hx] with q hq
  have hmx : max ‖q.1‖ (1/2) < r :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hq
  have hq' : ‖q.1‖ ≤ 1 := (le_max_left _ _).trans (hmx.le.trans hr')
  let v := reserveMoves p q.2 (order T d)
  refine hfib q.1 hq' (fun l => product v (f T l)) (fun l => (hp T l).fiber v q.1) ?_ j
  intro y hy hy'
  exact weighted p w ok s f hs ht he d hd hw y q.2 hy'
    (lt_of_le_of_lt (add_le_add_right hy _) hq)

include hr hr' in
omit [DecidableEq I] in
theorem base (hb : PolynomialFiber ∅ w ok) : Base w ok r := by
  intro g hg hz x hx
  have hm := max_lt (mem_ball_zero_iff.mp hx) hr
  exact hb x ((mem_ball_zero_iff.mp hx).le.trans hr') g (fun j => (hg j).on_fiber x)
    (fun y hy => hz y (mem_ball_zero_iff.mpr (hy.trans_lt hm)))

include hr hr' hw in
theorem step (n : ℕ) (plan : ∀ T : Finset I, T.card ≤ n → Nonempty (Plan G e T))
    (h : ∀ T : Finset I, T.card ≤ n → PolynomialFiber T w ok) :
    Elim w ok r n := by
  intro U _ hu a ha hz
  obtain ⟨plan'⟩ := plan U hu
  exact eliminate plan' w ok (supports I U.card) a (fun _ ht => mem_supports.mp ht)
    (mem_supports.mpr le_rfl) hz hw ha (h U hu) hr hr'

end SupportElimination
#print axioms SupportElimination.eliminate
#print axioms SupportElimination.base
#print axioms SupportElimination.step
