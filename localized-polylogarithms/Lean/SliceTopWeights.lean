import SliceTopReal

/-!
# Local polynomial independence for a finite family of arbitrary weights

The hypothesis is a single joint neighborhood of the free total zero and
the argument 1/2. There is no input bound on the largest weight.
-/
noncomputable section
open MvPolynomial PeriodCriterion Filter Finset
open scoped Classical Topology
namespace SliceTop
set_option maxHeartbeats 2200000

variable {R B I : Type*} [Fintype R] [Fintype B] [Fintype I]

theorem local_periods (p : I → R ⊕ B) (m : I → ℕ)
    (hm : ∀ i, 2 ≤ m i)
    (hu : Function.Injective (fun i => (p i,m i)))
    (hr : ∀ i, (place (p i)).other = none → Odd (m i))
    (a b : Axis R B → ℝ) (Q : Totals (Axis R B) ℂ) (P : I → Totals (Axis R B) ℂ)
    (h : ∀ᶠ ty in 𝓝 ((0,midpoint) : (Axis R B → ℝ) × (Axis R B → ℝ)),
      eval (realTotals a b ty.1 ty.2) Q +
        ∑ i, (zagier (m i) (splitTotal ty.2 (place (p i)).main) : ℂ) *
          eval (realTotals a b ty.1 ty.2) (P i) = 0) :
    Q = 0 ∧ ∀ i, P i = 0 := by
  let n := univ.sup m
  have hn (i : I) : m i ≤ n := Finset.le_sup (f := m) (mem_univ i)
  let r : I → Fin (n+1) := fun i =>
    ⟨m i - 2, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (hn i))⟩
  have he (i : I) : (r i).val + 2 = m i := Nat.sub_add_cancel (hm i)
  have hinj : Function.Injective (fun i => (p i,r i)) := by
    intro i j e
    have hp : p i = p j := congrArg Prod.fst e
    have hq : r i = r j := congrArg Prod.snd e
    have hmw : m i = m j := by rw [← he i,← he j,hq]
    exact hu (Prod.ext hp hmw)
  apply local_independence p r hinj (fun i hi => by rw [he i]; exact hr i hi) a b Q P
  rw [nhds_prod_eq] at h
  simpa only [he] using h.curry

end SliceTop
#print axioms SliceTop.local_periods
