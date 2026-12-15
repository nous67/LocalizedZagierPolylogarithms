import SliceTopField
import SliceFraction

/-!
# Differential identities over a domain

Work with denominator-cleared identities in an integral domain. The
diagonal equations force both denominators to be nonzero. Passing to
the field of fractions gives the differential system in SliceTopField.
-/
noncomputable section
open scoped Classical
namespace SliceTop
set_option maxHeartbeats 1800000

variable {J k A : Type*} {N : ℕ} [Field k] [CommRing A] [Algebra k A]

structure DomainDifferential (δ : J → Derivation k A A) (w : J → A) (v : Slot J N → A) : Prop where
  coord : ∀ j i, δ j (w i) = if i = j then 1 else 0
  log : ∀ j i, w j * δ j (v (U i)) = if i = j then 1 else 0
  first : ∀ j i, (1 - w j) * δ j (v (chain i 0)) = if i = j then 1 else 0
  next : ∀ j i (l : Fin N), w j * δ j (v (chain i l.succ)) =
    if i = j then v (chain i l.castSucc) else 0

namespace DomainDifferential
variable {δ : J → Derivation k A A} {w : J → A} {v : Slot J N → A}

theorem coord_ne [Nontrivial A] (h : DomainDifferential δ w v) (j : J) : w j ≠ 0 := by
  intro he
  simpa [he] using h.log j j

theorem complement_ne [Nontrivial A] (h : DomainDifferential δ w v) (j : J) : 1 - w j ≠ 0 := by
  intro he
  simpa [he] using h.first j j

private theorem cancel (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    {a b c : A} (ha : a ≠ 0) (he : a * b = c) :
    algebraMap A K b = (algebraMap A K a)⁻¹ * algebraMap A K c := by
  rw [← he,map_mul,inv_mul_cancel_left₀ (SliceFraction.map_ne K ha)]

variable [IsDomain A]

theorem toFraction (h : DomainDifferential δ w v)
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K] :
    Differential (fun j => SliceFraction.extendTo K (δ j))
      (fun i => algebraMap A K (w i)) (fun s => algebraMap A K (v s)) := by
  constructor
  · intro j i
    rw [SliceFraction.extendTo_apply,h.coord]
    split <;> simp
  · intro j i
    rw [SliceFraction.extendTo_apply,cancel K (h.coord_ne j) (h.log j i)]
    split <;> simp
  · intro j i
    rw [SliceFraction.extendTo_apply,cancel K (h.complement_ne j) (h.first j i)]
    split <;> simp
  · intro j i l
    rw [SliceFraction.extendTo_apply,cancel K (h.coord_ne j) (h.next j i l)]
    split <;> simp

theorem fraction (h : DomainDifferential δ w v) :
    Differential (fun j => SliceFraction.extend (δ j))
      (fun i => algebraMap A (FractionRing A) (w i))
      (fun s => algebraMap A (FractionRing A) (v s)) :=
  h.toFraction (FractionRing A)

end DomainDifferential
end SliceTop

#print axioms SliceTop.DomainDifferential.toFraction
#print axioms SliceTop.DomainDifferential.fraction
