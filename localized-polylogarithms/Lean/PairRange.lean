import ExactCenters

/-!
# Sharp numerical budgets for paired labels

Each of g, h, k counts prescribed pairs.  The distinguished group
has g pairs, with h ≤ g and k ≤ g.  The length r also counts pairs.
These equivalences concern the hypotheses used in two proofs.
They do not give lower bounds on lengths in a conjecture.
-/
namespace PairRange

/-- The head and tail for the test of a single group. -/
def Fits (r g h k : ℕ) : Prop :=
  ∃ t : ℕ, t + 1 + 2*g = 2*r ∧ 2*(h+k) ≤ t

/-- Uniformity includes the ability to accommodate each prescription. -/
def Centers (N r : ℕ) : Prop :=
  ∀ g h k : ℕ, g+h+k ≤ 2*N → Fits r g h k ∧ Fits r h g k ∧ Fits r k g h

/-- Existence of the split into two free blocks in Section 8.1. -/
def Split (N r : ℕ) : Prop :=
  ∀ g h k : ℕ, h ≤ g → k ≤ g → g+h+k ≤ 2*N →
    ∃ a b : ℕ, a + b + 2*g = 2*r ∧ a ≥ b ∧ b = 2*(h+k)+1

theorem fits_iff (r g h k : ℕ) : Fits r g h k ↔ g+h+k < r := by
  constructor
  · rintro ⟨t, ht, hb⟩
    omega
  · intro hs
    exact ⟨2*r - 2*g - 1, by omega, by omega⟩

theorem centers_iff (N r : ℕ) : Centers N r ↔ 2*N + 1 ≤ r := by
  constructor
  · intro h
    have := (fits_iff r (2*N) 0 0).mp (h (2*N) 0 0 (by omega)).1
    omega
  · intro h g j k hs
    simp only [fits_iff]
    omega

theorem split_iff (N r : ℕ) : Split N r ↔ 10*N/3 + 1 ≤ r := by
  constructor
  · intro h
    have hm : N%3 = 0 ∨ N%3 = 1 ∨ N%3 = 2 := by omega
    have heq := Nat.mod_add_div N 3
    obtain ⟨a,b,ha,hb,he⟩ := h ((2*N+2)/3) ((2*N+1)/3) (2*N/3)
      (by omega) (by omega) (by rcases hm with u|u|u <;> omega)
    rcases hm with u|u|u <;> omega
  · intro hr g h k hh hk hs
    exact (ExactCenters.paired_budget hh hk hs hr).2

theorem split_implies_centers (N r : ℕ) (h : Split N r) : Centers N r := by
  rw [split_iff] at h
  rw [centers_iff]
  omega

/-- In weight five the tight split uses the prescription (4,3,3). -/
theorem five :
    (∀ r, Centers 5 r ↔ 11 ≤ r) ∧ (∀ r, Split 5 r ↔ 17 ≤ r) ∧
    (∀ a b : ℕ, a + b + 2*4 = 2*17 → a ≥ b → b = 2*(3+3)+1 → a = 13 ∧ b = 13) := by
  refine ⟨fun r => centers_iff 5 r, fun r => split_iff 5 r, ?_⟩
  omega

end PairRange
#print axioms PairRange.fits_iff
#print axioms PairRange.centers_iff
#print axioms PairRange.split_iff
#print axioms PairRange.split_implies_centers
#print axioms PairRange.five
