import SliceResidueCoordinate
import SliceTopRelation

/-!
# The residue rule for the polynomial independence argument

Different coordinates can have different constant fields. Only the
individual rational presentations enter the proof.
-/

noncomputable section
namespace SliceResidue
set_option maxHeartbeats 1600000

variable {k K L E J : Type*} [Field k] [Field K] [Field L] [Algebra k L]

theorem residueRule [CharZero K] (e : RatFunc K ≃+* L) (δ : Derivation k L L)
    (hC : ∀ c : K, δ (e (RatFunc.C c)) = 0) (hX : δ (e RatFunc.X) = 1) :
    SliceTop.ResidueRule δ (e RatFunc.X) := by
  intro a b t ha hb ht
  have he : δ (-t) = a / e RatFunc.X + b / (1 - e RatFunc.X) := by
    rw [map_neg,div_eq_mul_inv,div_eq_mul_inv]
    linear_combination -ht
  obtain ⟨h₁,h₂,_⟩ := coordinate_residues e δ hC hX ha hb he
  exact ⟨h₁,h₂⟩

theorem canonical_rule [CharZero K] :
    SliceTop.ResidueRule (derivation K) RatFunc.X :=
  residueRule (RingEquiv.refl (RatFunc K)) _ diff_C derivation_X

variable [Fintype J] [CharZero L] [Field E] [Algebra L E] [Algebra k E] {N : ℕ}

/-- All coefficients are in L. Each e j isolates the j-th variable over
the coefficient field F j of the remaining variables. -/
theorem injective (F : J → Type*) [∀ j, Field (F j)] [∀ j, CharZero (F j)]
    (e : ∀ j, RatFunc (F j) ≃+* L) (δ : J → Derivation k L L)
    (hC : ∀ j c, δ j (e j (RatFunc.C c)) = 0) (hX : ∀ j, δ j (e j RatFunc.X) = 1)
    (ev : SliceTop.Poly J L N →ₐ[L] E) (target : J → Derivation k E E)
    (hd : ∀ j P, ev (SliceTop.total δ (fun i => e i RatFunc.X) j P) = target j (ev P)) :
    Function.Injective ev :=
  SliceTop.injective δ _ ev target hd (fun j => residueRule (e j) (δ j) (hC j) (hX j))

end SliceResidue

#print axioms SliceResidue.residueRule
#print axioms SliceResidue.canonical_rule
#print axioms SliceResidue.injective
