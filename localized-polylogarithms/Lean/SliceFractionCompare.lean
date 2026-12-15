import SliceFractionTop
import SliceTopLocal

/-!
# Algebraic independence and coefficient comparison over a domain

Pass the first derivative identities to the fraction field. Algebraic
independence descends along the algebra map. For coefficient comparison
we transport the evaluated identity itself, including the three faces
and the correction terms, before applying the field result.
-/

noncomputable section
open MvPolynomial
open scoped Classical
namespace SliceTop
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000

variable {J I k A : Type*} {N : ℕ} [Field k] [CommRing A] [Algebra k A]

theorem map_values {B : Type*} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (a b t : J → k) (v : Slot J N → A) :
    (fun j => φ (values a b t v j)) = values a b t (fun s => φ (v s)) := by
  funext j
  rcases j with ⟨j,_|_|_⟩ <;> simp [values]

theorem map_variables {B : Type*} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (t : J → k) (v : Slot J N → A) :
    (fun j => φ (Sum.elim (algebraMap k A ∘ t) v j)) =
      Sum.elim (algebraMap k B ∘ t) (fun s => φ (v s)) := by
  funext j
  cases j <;> simp

namespace DomainDifferential

variable [IsDomain A] [CharZero A] [Fintype J]
    {δ : J → Derivation k A A} {w : J → A} {v : Slot J N → A}

theorem independent (hd : DomainDifferential δ w v) : AlgebraicIndependent k v :=
  AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k A (FractionRing A)) hd.fraction.independent

theorem joint (hd : DomainDifferential δ w v) : AlgebraicIndependent k (Sum.elim v w) := by
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k A (FractionRing A))
  have he : (IsScalarTower.toAlgHom k A (FractionRing A)) ∘ Sum.elim v w =
      Sum.elim (fun s => algebraMap A (FractionRing A) (v s))
        (fun j => algebraMap A (FractionRing A) (w j)) := by
    funext j
    cases j <;> rfl
  rw [he]
  exact hd.fraction.joint

theorem compare [Fintype I] (hd : DomainDifferential δ w v)
    {T : Set (J → k)} (hT : Determines T)
    {c : I → J} {r : I → Fin N} {f : I → Free J k N}
    (hf : Triangular (fun i => lead (c i) (r i)) (fun i => (r i).val) f)
    (a b : J → k) (Q : Totals J k) (P : I → Totals J k)
    (h : ∀ t ∈ T, aeval (values a b t v) Q +
      ∑ i, aeval (Sum.elim (algebraMap k A ∘ t) v) (f i) *
        aeval (values a b t v) (P i) = 0) :
    Q = 0 ∧ ∀ i, P i = 0 := by
  apply hd.fraction.compare hT hf a b Q P
  intro t ht
  have he := congrArg (IsScalarTower.toAlgHom k A (FractionRing A)) (h t ht)
  simp only [map_zero,map_add,map_sum,map_mul,comp_aeval_apply,map_values,map_variables] at he
  exact he

end DomainDifferential
end SliceTop

#print axioms SliceTop.DomainDifferential.independent
#print axioms SliceTop.DomainDifferential.joint
#print axioms SliceTop.DomainDifferential.compare
