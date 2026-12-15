import Mathlib

/-!
# Cancellation on the edges of an ordered cyclic tuple

The specialization law is needed only on tuples whose reduction is
nonconstant. Deleting either endpoint of an equal-residue edge preserves
this condition. The two reduced deletions agree in order on interior
edges and agree after one rotation across the boundary.
-/

namespace EdgeCancellation

variable {n : ℕ} {X B M : Type*}

/-- Delete one entry, preserving the order on the remaining entries. -/
def eraseAt (x : Fin (n + 1) → X) (i : Fin (n + 1)) : Fin n → X := x ∘ i.succAbove

/-- Removing a duplicated value preserves every value of the original tuple. -/
theorem exists_after_erase (z : Fin (n + 1) → B) {p q : Fin (n + 1)}
    (hpq : p ≠ q) (he : z p = z q) (i : Fin (n + 1)) :
    ∃ j, eraseAt z p j = z i := by
  rcases Fin.eq_self_or_eq_succAbove p q with h | ⟨j, hj⟩
  · exact (hpq h.symm).elim
  rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨k, rfl⟩
  · exact ⟨j, (congrArg z hj).symm.trans he.symm⟩
  · exact ⟨k, rfl⟩

theorem nonconstant_after_erase (z : Fin (n + 1) → B) {p q : Fin (n + 1)}
    (hpq : p ≠ q) (he : z p = z q) (hz : ∃ i j, z i ≠ z j) :
    ∃ i j, eraseAt z p i ≠ eraseAt z p j := by
  obtain ⟨u, v, huv⟩ := hz
  obtain ⟨i, hi⟩ := exists_after_erase z hpq he u
  obtain ⟨j, hj⟩ := exists_after_erase z hpq he v
  exact ⟨i, j, by rwa [hi, hj]⟩

/-- Consecutive equal entries give identical ordered deletions. -/
theorem erase_interior (z : Fin (n + 1) → B) (i : Fin n)
    (he : z i.castSucc = z i.succ) :
    eraseAt z i.castSucc = eraseAt z i.succ := by
  funext j
  change z (i.castSucc.succAbove j) = z (i.succ.succAbove j)
  rcases lt_trichotomy j i with h | rfl | h
  · rw [Fin.succAbove_castSucc_of_lt _ _ h, Fin.succAbove_succ_of_le _ _ h.le]
  · rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self]
    exact he.symm
  · rw [Fin.succAbove_castSucc_of_le _ _ h.le, Fin.succAbove_succ_of_lt _ _ h]

/-- At the closing edge the first deletion is a rotation of the last. -/
theorem erase_boundary (z : Fin (n + 2) → B) (he : z (Fin.last _) = z 0) :
    eraseAt z 0 = fun j => eraseAt z (Fin.last _) (j + 1) := by
  funext j
  simp only [eraseAt, Function.comp_apply, Fin.succAbove_zero, Fin.succAbove_last]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.succ_last, Fin.last_add_one, Fin.castSucc_zero]
    exact he
  · rw [Fin.coeSucc_eq_succ, Fin.castSucc_succ]

/-- The evaluation is determined by reduction on the two faces of every
equal-residue edge, and the two values agree. -/
theorem equal_specializations (x : Fin (n + 2) → X) (r : X → B)
    (S : (Fin (n + 1) → X) → M) (E : (Fin (n + 1) → B) → M)
    (hx : ∃ i j, r (x i) ≠ r (x j))
    (hs : ∀ y : Fin (n + 1) → X, (∃ i j, r (y i) ≠ r (y j)) → S y = E (r ∘ y))
    (hc : ∀ z : Fin (n + 1) → B, E (fun j => z (j + 1)) = E z)
    (i : Fin (n + 2)) (he : r (x i) = r (x (i + 1))) :
    S (eraseAt x i) = S (eraseAt x (i + 1)) := by
  have hn : i ≠ i + 1 := by
    intro h
    have h1 : (0 : Fin (n + 2)) = 1 := add_left_cancel ((add_zero i).trans h)
    exact zero_ne_one h1
  rw [hs (eraseAt x i) (nonconstant_after_erase (r ∘ x) hn he hx),
      hs (eraseAt x (i + 1)) (nonconstant_after_erase (r ∘ x) hn.symm he.symm hx)]
  change E (eraseAt (r ∘ x) i) = E (eraseAt (r ∘ x) (i + 1))
  revert he
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.last_add_one]
    intro h
    rw [erase_boundary (r ∘ x) h, hc]
  · rw [Fin.coeSucc_eq_succ]
    intro h
    rw [erase_interior (r ∘ x) j h]

/-- The full cyclic weighted difference vanishes term by term. -/
theorem sum_eq_zero [AddCommGroup M] [Module ℚ M]
    (x : Fin (n + 2) → X) (r : X → B)
    (S : (Fin (n + 1) → X) → M) (E : (Fin (n + 1) → B) → M)
    (hx : ∃ i j, r (x i) ≠ r (x j))
    (hs : ∀ y : Fin (n + 1) → X, (∃ i j, r (y i) ≠ r (y j)) → S y = E (r ∘ y))
    (hc : ∀ z : Fin (n + 1) → B, E (fun j => z (j + 1)) = E z)
    (w : Fin (n + 2) → ℚ) (hw : ∀ i, r (x i) ≠ r (x (i + 1)) → w i = 0) :
    ∑ i, w i • (S (eraseAt x i) - S (eraseAt x (i + 1))) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases he : r (x i) = r (x (i + 1))
  · rw [equal_specializations x r S E hx hs hc i he, sub_self, smul_zero]
  · rw [hw i he, zero_smul]

end EdgeCancellation

