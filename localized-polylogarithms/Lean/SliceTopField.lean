import SliceTopEvaluation

/-!
# First derivative identities in an ambient differential field
-/
noncomputable section
open scoped Classical
namespace SliceTop

variable {J k L : Type*} {N : ℕ} [Field k] [Field L] [Algebra k L]

/-- No commutativity assumption on the family of derivations is needed. -/
structure Differential (δ : J → Derivation k L L) (w : J → L) (v : Slot J N → L) : Prop where
  coord : ∀ j i, δ j (w i) = if i = j then 1 else 0
  log : ∀ j i, δ j (v (U i)) = if i = j then (w j)⁻¹ else 0
  first : ∀ j i, δ j (v (chain i 0)) = if i = j then (1-w j)⁻¹ else 0
  next : ∀ j i (l : Fin N), δ j (v (chain i l.succ)) =
    if i = j then (w j)⁻¹ * v (chain i l.castSucc) else 0

end SliceTop
#print axioms SliceTop.Differential
