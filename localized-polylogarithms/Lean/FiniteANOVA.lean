import SymbolRows

/-!
# Centered components on a finite product

A function involving a set of labels is split into its average in one
coordinate and its residual there. The two resulting functions are
handled recursively. Averaging commutes in different coordinates, so
each step preserves earlier centering. This treats signed functions
and permits a different alphabet and a different law at every label.
-/
noncomputable section
open Finset Function
namespace FiniteANOVA

variable {I : Type*} [Fintype I] [DecidableEq I]
  {α : I → Type*} [∀ i, Fintype (α i)] {n : ℕ}
  (w : ∀ i, α i → ℝ)

def Has (n : ℕ) (G : (∀ i, α i) → ℝ) : Prop :=
  ∃ g : (∀ i, α i) → {s : Finset I // s.card ≤ n} → ℝ,
    (∀ y, ∑ s, g y s = G y) ∧
    (∀ s y z, (∀ i ∈ s.val, y i = z i) → g y s = g z s) ∧
    (∀ s i, i ∈ s.val → ∀ y, ∑ a, w i a * g (update y i a) s = 0)

theorem add {G H : (∀ i, α i) → ℝ} (hG : Has w n G) (hH : Has w n H) :
    Has w n (G + H) := by
  obtain ⟨g,gt,gs,gc⟩ := hG
  obtain ⟨h,ht,hs,hc⟩ := hH
  refine ⟨fun y s => g y s + h y s, ?_, ?_, ?_⟩
  · intro y
    rw [sum_add_distrib, gt, ht, Pi.add_apply]
  · intro s y z hyz
    dsimp only
    rw [gs s y z hyz, hs s y z hyz]
  · intro s i hi y
    simp only [mul_add, sum_add_distrib, gc s i hi y, hc s i hi y, add_zero]

theorem smul {G : (∀ i, α i) → ℝ} (r : ℝ) (hG : Has w n G) :
    Has w n (r • G) := by
  obtain ⟨g,gt,gs,gc⟩ := hG
  refine ⟨fun y s => r * g y s, ?_, ?_, ?_⟩
  · intro y
    rw [← mul_sum, gt, Pi.smul_apply, smul_eq_mul]
  · intro s y z hyz
    dsimp only
    rw [gs s y z hyz]
  · intro s i hi y
    simp only [mul_left_comm (w i _) r, ← mul_sum, gc s i hi y, mul_zero]

def avg (i : I) (G : (∀ i, α i) → ℝ) (y : ∀ i, α i) :=
  ∑ a, w i a * G (update y i a)

omit [Fintype I] in
theorem avg_comm {i j : I} (h : i ≠ j) (G : (∀ i, α i) → ℝ) (y : ∀ i, α i) :
    avg w i (avg w j G) y = avg w j (avg w i G) y := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [update_comm h, mul_left_comm]

variable (hw : ∀ i, ∑ a, w i a = 1)
include hw

theorem split (u s : Finset I) (hs : s.card ≤ n) (G : (∀ i, α i) → ℝ)
    (dep : ∀ y z, (∀ i ∈ s, y i = z i) → G y = G z)
    (zero : ∀ i ∈ s, i ∉ u → ∀ y, avg w i G y = 0) :
    Has w n G := by
  induction u using Finset.induction_on generalizing s G with
  | empty =>
    refine ⟨fun y t => if t = ⟨s,hs⟩ then G y else 0, ?_, ?_, ?_⟩
    · intro y
      simp
    · intro t y z hyz
      dsimp only
      split
      · next he => subst t; exact dep y z hyz
      · rfl
    · intro t i hi y
      by_cases he : t = ⟨s,hs⟩
      · subst t
        simp only [if_true]
        exact zero i hi (notMem_empty _) y
      · simp [he]
  | @insert i u hi ih =>
    by_cases his : i ∈ s
    · have old (j : I) (hj : j ∈ s) (hne : j ≠ i) (hju : j ∉ u) :
          ∀ y, avg w j G y = 0 :=
        zero j hj (by simp [hne,hju])
      have avdep (y z : ∀ i, α i) (hyz : ∀ j ∈ s.erase i, y j = z j) :
          avg w i G y = avg w i G z := by
        refine sum_congr rfl fun a _ => congrArg (w i a * ·) (dep _ _ ?_)
        intro j hj
        by_cases h : j = i
        · subst j; simp
        · rw [update_of_ne h, update_of_ne h, hyz j (mem_erase.mpr ⟨h,hj⟩)]
      have avzero (j : I) (hj : j ∈ s.erase i) (hju : j ∉ u) (y : ∀ i, α i) :
          avg w j (avg w i G) y = 0 := by
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        rw [avg_comm w hne]
        simp only [avg, show ∀ z, ∑ a, w j a * G (update z j a) = 0 from old j hj' hne hju,
          mul_zero, sum_const_zero]
      have hav := ih (s.erase i) ((card_le_card (erase_subset _ _)).trans hs)
        (avg w i G) avdep avzero
      have hres : Has w n (G - avg w i G) := by
        refine ih s hs _ ?_ ?_
        · intro y z hyz
          rw [Pi.sub_apply, Pi.sub_apply, dep y z hyz, avdep y z
            (fun j hj => hyz j (mem_erase.mp hj).2)]
        · intro j hj hju y
          change (∑ a, w j a * (G (update y j a) - avg w i G (update y j a))) = 0
          simp only [mul_sub, sum_sub_distrib]
          by_cases h : j = i
          · subst j
            simp only [avg, update_idem, ← sum_mul, hw, one_mul, sub_self]
          · exact sub_eq_zero.mpr ((old j hj h hju y).trans
              (avzero j (mem_erase.mpr ⟨h,hj⟩) hju y).symm)
      simpa only [sub_add_cancel] using add w hres hav
    · exact ih s hs G dep fun j hj hju =>
        zero j hj (by simp [show j ≠ i by rintro rfl; exact his hj, hju])

/-- The finite product decomposition into functions of at most n labels.
Each component integrates to zero separately in every label in its support. -/
theorem decompose (G : (∀ i, α i) → ℝ) (hG : G ∈ SymbolRows.small α n) :
    ∃ g : (∀ i, α i) → {s : Finset I // s.card ≤ n} → ℝ,
      (∀ y, ∑ s, g y s = G y) ∧
      (∀ s y z, (∀ i ∈ s.val, y i = z i) → g y s = g z s) ∧
      (∀ s i, i ∈ s.val → ∀ y, ∑ a, w i a * g (update y i a) s = 0) := by
  change Has w n G
  unfold SymbolRows.small at hG
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨s,hs,dep⟩ := h
    exact split w hw s s hs G dep fun _ hi h => (h hi).elim
  | zero => exact ⟨fun _ _ => 0, by simp, fun _ _ _ _ => rfl, by simp⟩
  | add _ _ _ _ h₁ h₂ => exact add w h₁ h₂
  | smul a _ _ h => exact smul w a h

end FiniteANOVA
#print axioms FiniteANOVA.decompose
