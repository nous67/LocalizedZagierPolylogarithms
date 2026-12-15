import GoncharovCutDepth
import GoncharovCutPresentationGrading

/-!
# Three-leaf tests for the Lie law of a truncated cyclic cut

Each of the three terms is a double sum of oriented cuts. Only values
on lists of length at least three occur. A double cut has no contribution
in weights below six. Since the correlators span the quotient, the Lie law
can be tested on single lists in the remaining weights.
-/
noncomputable section
open Finset
namespace GoncharovCut.Presentation
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type*}

/-- The scalar cut with its prescribed lower bounds on both children. -/
def cutBracket (a b : List F → ℚ) (L : List F) : ℚ :=
  ∑ j ∈ range L.length, ∑ r ∈ Icc 2 (L.length-3),
    (a (first L j r) * b (second L j r) - a (second L j r) * b (first L j r))

def JacobiAt (a b c : List F → ℚ) (L : List F) : Prop :=
  cutBracket a (cutBracket b c) L =
    cutBracket (cutBracket a b) c L + cutBracket b (cutBracket a c) L

theorem cutBracket_short (a b : List F → ℚ) (L : List F) (hL : L.length < 5) :
    cutBracket a b L = 0 := by
  have hr : Icc 2 (L.length-3) = ∅ := Icc_eq_empty_of_lt (by omega)
  simp [cutBracket,hr]

theorem cut_lengths (L : List F) (j : ℕ) {r : ℕ} (hr : r ∈ Icc 2 (L.length-3)) :
    (first L j r).length = r+1 ∧ (second L j r).length = L.length-r ∧
      3 ≤ (first L j r).length ∧ 3 ≤ (second L j r).length := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hr
  simp only [first,second,List.length_append,List.length_take,List.length_drop,List.length_rotate]
  omega

theorem two_cuts_short (a b c : List F → ℚ) (L : List F) (hL : L.length < 7) :
    cutBracket a (cutBracket b c) L = 0 ∧ cutBracket (cutBracket b c) a L = 0 := by
  constructor <;> refine sum_eq_zero fun j _ => sum_eq_zero fun r hr => ?_
  all_goals
    obtain ⟨h₁,h₂,h₃,h₄⟩ := cut_lengths L j hr
    rw [cutBracket_short b c (first L j r) (by omega),
      cutBracket_short b c (second L j r) (by omega)]
    simp

theorem jacobi_short (a b c : List F → ℚ) (L : List F) (hL : L.length < 7) :
    JacobiAt a b c L := by
  rw [JacobiAt,(two_cuts_short a b c L hL).1,(two_cuts_short c a b L hL).2,
    (two_cuts_short b a c L hL).1,zero_add]

variable (W : Submodule ℚ (Free F))

def test (a : Module.Dual ℚ (Space W)) (L : List F) : ℚ :=
  if 3 ≤ L.length then a (cor W L) else 0

variable [Field F] (hb : basic F ≤ W) (hc : Compatible W)

include hb in
theorem test_cyclic (a : Module.Dual ℚ (Space W)) (L : List F) (j : ℕ) :
    test W a (L.rotate j) = test W a L := by
  simp only [test,List.length_rotate,cyclic W hb]

theorem bracket_cor (a b : Module.Dual ℚ (Space W)) (L : List F) :
    dualBracket (coalgebra W hb hc).d a b (cor W L) =
      cutBracket (test W a) (test W b) L := by
  change dualBracket (descend W hc) a b (cor W L) = _
  simp only [dualBracket,LinearMap.comp_apply,descend_cor,cut,map_sum,cutBracket]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r hr => ?_
  obtain ⟨_,_,h₁,h₂⟩ := cut_lengths L j hr
  simp only [term,map_sub,TensorProduct.dualDistrib_apply,test,if_pos h₁,if_pos h₂]

theorem test_bracket (a b : Module.Dual ℚ (Space W)) :
    test W (dualBracket (coalgebra W hb hc).d a b) =
      cutBracket (test W a) (test W b) := by
  funext L
  rw [test,bracket_cor W hb hc]
  split
  · rfl
  · exact (cutBracket_short _ _ _ (by omega)).symm

theorem jacobi_cor_iff (a b c : Module.Dual ℚ (Space W)) (L : List F) :
    let d := (coalgebra W hb hc).d
    dualBracket d a (dualBracket d b c) (cor W L) =
      (dualBracket d (dualBracket d a b) c + dualBracket d b (dualBracket d a c)) (cor W L) ↔
    JacobiAt (test W a) (test W b) (test W c) L := by
  simp only [LinearMap.add_apply,bracket_cor W hb hc,test_bracket W hb hc,JacobiAt]

theorem jacobi_iff :
    (coalgebra W hb hc).Jacobi ↔
    ∀ a b c : Module.Dual ℚ (Space W), ∀ L : List F, 7 ≤ L.length →
      JacobiAt (test W a) (test W b) (test W c) L := by
  constructor
  · intro h a b c L _
    exact (jacobi_cor_iff W hb hc a b c L).mp (LinearMap.congr_fun (h a b c) _)
  · intro h a b c
    apply quotient_ext W
    intro L
    apply (jacobi_cor_iff W hb hc a b c L).mpr
    rcases lt_or_ge L.length 7 with hL|hL
    · exact jacobi_short _ _ _ L hL
    · exact h a b c L hL

end GoncharovCut.Presentation

#print axioms GoncharovCut.Presentation.jacobi_short
#print axioms GoncharovCut.Presentation.jacobi_iff
