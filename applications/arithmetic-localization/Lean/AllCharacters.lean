import FiniteBoxes
import TileIndex
import PrimitiveOrthogonality

/-! Enumerate all multiplicative characters of all nonzero moduli in
the norm range, plus the constant test. Primitivity is unnecessary. -/
noncomputable section
open NumberField Finset TileIndex
open scoped Classical
namespace ArithmeticLocalization.Assignment
variable {F : Type} [Field F] [NumberField F] {R : ℝ}

abbrev chars (q : ↥(moduli F R)) := MulChar (𝓞 F ⧸ q.val) ℂ

noncomputable def listChars (q : ↥(moduli F R)) : Fintype (chars q) := by
  letI := finite_quotient F q
  exact Fintype.ofFinite _

attribute [local instance] listChars

abbrev Character (F : Type) [Field F] [NumberField F] (R : ℝ) :=
  Option (Σ q : ↥(moduli F R), chars q)

def character (χ : Character F R) (x : 𝓞 F) : ℂ :=
  match χ with
  | none => 1
  | some ⟨q,ψ⟩ => ψ (Ideal.Quotient.mk q.val x)

theorem character_le (χ : Character F R) (x : 𝓞 F) : ‖character χ x‖ ≤ 1 := by
  rcases χ with _|⟨q,ψ⟩
  · simp [character]
  · letI := finite_quotient F q
    exact PrimitiveOrthogonality.norm_le_one ψ _

theorem characters (F : Type) [Field F] [NumberField F] (hr : 0 < R) :
    (Fintype.card (Character F R):ℝ) ≤ zetaBound F * R^3 + 1 := by
  rw [Fintype.card_option,Fintype.card_sigma,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  refine add_le_add ?_ le_rfl
  refine le_trans ?_ (TileIndex.count F hr)
  apply le_of_eq
  exact sum_congr rfl (fun q _ => by
    letI := finite_quotient F q
    rw [← Nat.card_eq_fintype_card]
    exact congrArg (Nat.cast : ℕ → ℝ)
      (MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity (𝓞 F ⧸ q.val) ℂ))

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.character_le
#print axioms ArithmeticLocalization.Assignment.characters
