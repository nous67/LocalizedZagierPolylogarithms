import SliceResidueRestrict

/-!
# Independence of the coordinates together with the logarithmic chains

The differentiated coordinate is transcendental over the kernel field
of its partial derivative. That field contains the other coordinates.
This proves their algebraic independence and allows the coefficient
field in the polynomial relation theorem to be expanded out explicitly.
-/

noncomputable section
open scoped Classical
namespace SliceResidue
set_option maxHeartbeats 1800000

variable {k L J I : Type*} [Field k] [Field L] [Algebra k L] [CharZero L]
    (w : J → L) (δ : J → Derivation k L L)
    (hcoords : ∀ j i, δ j (w i) = if i = j then 1 else 0)

include hcoords in
theorem coords_independent : AlgebraicIndependent k w := by
  apply algebraicIndependent_of_finite_type' (algebraMap k L).injective
  intro t _ _ i hi
  have hs : Algebra.adjoin k (w '' t) ≤ (constants (δ i)).toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,hj,rfl⟩
    change δ i (w j) = 0
    rw [hcoords,if_neg (show j ≠ i from fun h => hi (h ▸ hj))]
  apply Transcendental.of_tower_top_of_subalgebra_le hs
  have hd : δ i (w i) = 1 := by rw [hcoords,if_pos rfl]
  exact transcendental (overConstants (δ i)) hd

include hcoords in
theorem joint_independent {v : I → L} (hv : AlgebraicIndependent (coefficients k w) v) :
    AlgebraicIndependent k (Sum.elim v w) := by
  refine (coords_independent w δ hcoords).sumElim_of_tower ?_ hv
  rintro _ ⟨i,rfl⟩
  exact ⟨coord k w i,rfl⟩

end SliceResidue
#print axioms SliceResidue.coords_independent
#print axioms SliceResidue.joint_independent
