import SliceTopField
import SliceTopComparison
import SliceResidueJoint

/-!
# The algebraic local independence argument in a differential field

The rational coefficient field and its restricted derivations are constructed
inside the ambient field. The assumed identities involve only first derivatives.
-/
noncomputable section
open MvPolynomial SliceResidue
open scoped Classical
namespace SliceTop.Differential
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 190000

variable {J I k L : Type*} {N : ℕ} [Field k] [Field L] [Algebra k L] [CharZero L]
    [Fintype J] {δ : J → Derivation k L L} {w : J → L} {v : Slot J N → L}

theorem rational (h : Differential δ w v) : AlgebraicIndependent (coefficients k w) v := by
  have ho (j i : J) (hij : i ≠ j) : δ j (w i) = 0 := by rw [h.coord,if_neg hij]
  have hj (j : J) : δ j (w j) = 1 := by rw [h.coord,if_pos rfl]
  let d := fun j => SliceResidue.restrict w (δ j) (partial_mem w (δ j) j (ho j) (hj j))
  have hd : Rules d (SliceResidue.coord k w) δ v := by
    refine ⟨fun _ _ => rfl,?_,?_,?_⟩
    · intro j i
      rw [h.log,map_inv₀]
      rfl
    · intro j i
      rw [h.first,map_inv₀,map_sub,map_one]
      rfl
    · intro j i l
      rw [h.next,map_inv₀]
      rfl
  exact hd.independent (fun j => restricted_rule w (δ j) _ j (ho j) (hj j))

theorem joint (h : Differential δ w v) : AlgebraicIndependent k (Sum.elim v w) :=
  joint_independent w δ h.coord h.rational

theorem independent (h : Differential δ w v) : AlgebraicIndependent k v :=
  h.rational.restrictScalars (algebraMap k (coefficients k w)).injective

theorem compare [Fintype I] (hd : Differential δ w v)
    {T : Set (J → k)} (hT : Determines T)
    {c : I → J} {r : I → Fin N} {f : I → Free J k N}
    (hf : Triangular (fun i => lead (c i) (r i)) (fun i => (r i).val) f)
    (a b : J → k) (Q : Totals J k) (P : I → Totals J k)
    (h : ∀ t ∈ T, aeval (values a b t v) Q +
      ∑ i, aeval (Sum.elim (algebraMap k L ∘ t) v) (f i) *
        aeval (values a b t v) (P i) = 0) :
    Q = 0 ∧ ∀ i, P i = 0 := by
  letI : CharZero k := ⟨by
    intro x y e
    apply Nat.cast_injective (R := L)
    simpa using congrArg (algebraMap k L) e⟩
  exact SliceTop.compare hT hd.independent hf a b Q P h

end SliceTop.Differential
#print axioms SliceTop.Differential.rational
#print axioms SliceTop.Differential.independent
#print axioms SliceTop.Differential.compare
#print axioms SliceTop.Differential.joint
