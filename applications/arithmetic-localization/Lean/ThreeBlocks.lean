import EnlargedTriple

/-! Three blocks of r positions. A prescription includes values for
all positions but uses only the indicated ones. The original sign on
the third coefficient is maintained throughout. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F : Type} [Field F] [NumberField F]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}
open WeightFive.FourierCount
variable {m : ℕ} {g : S → Axis F → ℝ}
open Condition Factors
variable {r n K J : ℕ} {d : MainData.Coeff F} {H B : ℝ}
open Lifts
abbrev Slot (r : ℕ) := Fin 3 × Fin r
def row (i : Fin 3) (j : Fin r) : Slot r := (i,j)

structure Experiment (d : MainData.Coeff F) (b X T : ℝ) (r : ℕ) [NeZero r] where
  S : Finset (𝓞 F)
  w : S → ℝ
  g : S → Axis F → ℝ
  c : Palette F X → Slot r
  m : ℕ
  h : Prepared (1/b) b T X m S w g c
  avoid : ∀ z ∈ S, IsCoprime z (d.a*d.b*d.c)
  p : Fin 3 → Fin r → Prop
  v : ∀ i, (system h (row i)).Samples

namespace Experiment
variable [NeZero r] (e : Experiment d b X T r)

def block (i : Fin 3) := (system e.h (row i)).block (e.p i) (e.v i)
def z (i : Fin 3) (j : Fin r) := (system e.h (row i)).z j (e.v i j)
def fixed (i : Fin 3) := (e.block i).fixed
abbrev Positions := Σ i, Subtype (e.p i)
def frozenAt (j : e.Positions) := e.z j.1 j.2.val

theorem mem (i : Fin 3) (j : Fin r) : e.z i j ∈ e.S := (e.v i j).val.property

theorem nonzero (i : Fin 3) : e.fixed i ≠ 0 := by
  change (∏ j : Subtype (e.p i), e.z i j.val) ≠ 0
  exact prod_ne_zero_iff.mpr (fun j _ => e.h.input.nonzero _ (e.mem i j.val))

theorem coprime (i : Fin 3) : IsCoprime (e.fixed i) (d.a*d.b*d.c) :=
  IsCoprime.prod_left (fun j _ => e.avoid _ (e.mem i j.val))

theorem disjoint (i j : Fin 3) (hij : i ≠ j) : IsCoprime (e.fixed i) (e.fixed j) := by
  apply IsCoprime.prod_left
  intro u _
  apply IsCoprime.prod_right
  intro v _
  have hn : row i u.val ≠ row j v.val := fun h => hij (congrArg Prod.fst h)
  exact e.h.input.separation e.c hn (e.v i u.val).val (e.v j v.val).val
    (mem_filter.mp (e.v i u.val).property).2 (mem_filter.mp (e.v j v.val).property).2

def coeff := enlarge d e.fixed e.nonzero e.coprime e.disjoint

theorem support (hx : 0 < X) (hc : Fintype.card e.Positions ≤ 2*n)
    (hj : (Euler.support F d).card ≤ J) (hs : Euler.support F d ⊆ primesUpTo F X) :
    Nonempty (Frozen d e.coeff J n X) := by
  refine e.h.input.record hx e.frozenAt (fun j => e.mem _ _) hc ?_ hj hs
  rw [Fintype.prod_sigma]
  have h : (∏ i, ∏ j : Subtype (e.p i), e.frozenAt ⟨i,j⟩) =
      e.fixed 0 * e.fixed 1 * e.fixed 2 := by
    change (∏ i : Fin 3, e.fixed i) = _
    rw [Fin.prod_univ_three]
  rw [h]
  change d.a * e.fixed 0 * (d.b * e.fixed 1) * (d.c * e.fixed 2) = _
  ring

theorem subcard (i : Fin 3) : Fintype.card (Subtype (e.p i)) ≤ Fintype.card e.Positions :=
  Fintype.card_le_of_injective (fun j => (⟨i,j⟩ : e.Positions)) (by
    intro j k h
    simpa using h)

end Experiment

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.Experiment.coeff
#print axioms ArithmeticLocalization.Assignment.Experiment.support
#print axioms ArithmeticLocalization.Assignment.Experiment.subcard
