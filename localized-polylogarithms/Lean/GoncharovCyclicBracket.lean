import GoncharovCyclicConvert
import GoncharovCyclicLinear

/-!
# The Jacobi identity from cancellation of two cyclic cuts

The defect of the Lie identity, evaluated on three list functions,
is the double cut of their alternating determinant. Its three columns
are invariant under rotation whenever the tests are cyclic.
-/

noncomputable section
open GoncharovCut.Presentation

namespace CyclicSum
set_option maxHeartbeats 1900000
variable {X : Type*}

def determinant (a b c : List X → ℚ) : Tri X := fun U V W =>
  (a U * b V - a V * b U) * c W + (b U * c V - b V * c U) * a W -
    (a U * c V - a V * c U) * b W

theorem determinant_alt (a b c : List X → ℚ)
    (ha : ∀ L j, a (L.rotate j) = a L) (hb : ∀ L j, b (L.rotate j) = b L)
    (hc : ∀ L j, c (L.rotate j) = c L) : Alt (determinant a b c) := by
  constructor
  · intro U V W
    unfold determinant
    ring
  · intro U V W
    unfold determinant
    ring
  · intro U V W Q
    have h (f : List X → ℚ) (hf : ∀ L j, f (L.rotate j) = f L) :
        f (U ++ V) = f (V ++ U) := by
      rw [← hf (U ++ V) U.length, List.rotate_append_length_eq]
    simp only [determinant,h a ha,h b hb,h c hc]

private theorem det_part (a b c : List X → ℚ)
    (za : ∀ L, L.length < 3 → a L = 0) (zb : ∀ L, L.length < 3 → b L = 0)
    (zc : ∀ L, L.length < 3 → c L = 0) (U W : List X) :
    part U (fun P Q => determinant a b c P Q W) =
      cutBracket a b U * c W + cutBracket b c U * a W - cutBracket a c U * b W := by
  rw [convertBracket a b za zb,convertBracket b c zb zc,convertBracket a c za zc,
    ← part_mul,← part_mul,← part_mul,← part_add,← part_sub]
  rfl

theorem nest_determinant (a b c : List X → ℚ)
    (za : ∀ L, L.length < 3 → a L = 0) (zb : ∀ L, L.length < 3 → b L = 0)
    (zc : ∀ L, L.length < 3 → c L = 0) (L : List X) :
    nest L (determinant a b c) =
      cutBracket (cutBracket a b) c L + cutBracket b (cutBracket a c) L -
        cutBracket a (cutBracket b c) L := by
  have hcut (p q : List X → ℚ) (U : List X) (hu : U.length < 3) :
      cutBracket p q U = 0 := cutBracket_short p q U (by omega)
  rw [convertBracket (cutBracket a b) c (hcut a b) zc,
    convertBracket b (cutBracket a c) zb (hcut a c),
    convertBracket a (cutBracket b c) za (hcut b c),← part_add,← part_sub,nest]
  apply congrArg (part L)
  funext U V
  rw [det_part a b c za zb zc,det_part a b c za zb zc]
  ring

theorem lie (cancel : ∀ (L : List X) (T : Tri X), Alt T → nest L T = 0)
    (a b c : List X → ℚ) (ha : ∀ L j, a (L.rotate j) = a L)
    (hb : ∀ L j, b (L.rotate j) = b L) (hc : ∀ L j, c (L.rotate j) = c L)
    (za : ∀ L, L.length < 3 → a L = 0) (zb : ∀ L, L.length < 3 → b L = 0)
    (zc : ∀ L, L.length < 3 → c L = 0) (L : List X) : JacobiAt a b c L := by
  have h := cancel L _ (determinant_alt a b c ha hb hc)
  rw [nest_determinant a b c za zb zc] at h
  exact (sub_eq_zero.mp h).symm

end CyclicSum

namespace GoncharovCut.Presentation
open CyclicSum
variable {F : Type*} [Field F]

theorem jacobi_of_cancel (W : Submodule ℚ (Free F)) (hb : basic F ≤ W) (hc : Compatible W)
    (cancel : ∀ (L : List F) (T : Tri F), Alt T → nest L T = 0) :
    (coalgebra W hb hc).Jacobi := by
  rw [jacobi_iff W hb hc]
  intro a b c L _
  have hz (f : Module.Dual ℚ (Space W)) (U : List F) (hu : U.length < 3) : test W f U = 0 :=
    if_neg (not_le.mpr hu)
  exact CyclicSum.lie cancel _ _ _ (test_cyclic W hb a) (test_cyclic W hb b)
    (test_cyclic W hb c) (hz a) (hz b) (hz c) L

end GoncharovCut.Presentation
#print axioms CyclicSum.lie
#print axioms GoncharovCut.Presentation.jacobi_of_cancel
