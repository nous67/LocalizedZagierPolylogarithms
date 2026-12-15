import SlicePolylogCorrected
import SliceTopCoordinates

/-!
# Corrected periods on the real slice of the independent variables

A real place contributes its own coordinate. At a complex place the
two independent holomorphic coordinates now take conjugate values.
-/
noncomputable section
open SliceTop PeriodCriterion MvPolynomial
open scoped ComplexConjugate
namespace SlicePolylog
set_option maxHeartbeats 1300000
variable {R B : Type*} {N : ℕ} (t : Axis R B → ℂ) (y : Axis R B → ℝ) (i : R ⊕ B)

theorem split_real (h : (place i).other = none) :
    conj (splitTotal y (place i).main) = splitTotal y (place i).main := by
  cases i with
  | inl j => simp [place,splitTotal,splitPoly]
  | inr j => simp [place] at h

theorem split_other (j : Axis R B) (h : (place i).other = some j) :
    splitTotal y j = conj (splitTotal y (place i).main) := by
  cases i with
  | inl a => simp [place] at h
  | inr b =>
    have he : (Sum.inr (b,true) : Axis R B) = j := Option.some.inj h
    subst j
    simp [place,splitTotal,splitPoly,sub_eq_add_neg]

theorem eval_place (r : Fin N)
    (hs : splitTotal y (place i).main ∈ Complex.slitPlane)
    (hd : ‖splitTotal y (place i).main‖ < 1)
    (hr : (place i).other = none → Odd (r.val+2)) :
    eval (Sum.elim t (SliceAnalytic.point N (splitTotal y))) ((place i).corrected r) =
      (zagier (r.val+2) (splitTotal y (place i).main) : ℂ) :=
  eval_corrected _ _ _ _ hs hd (fun h => ⟨split_real y i h,hr h⟩) (split_other y i)

end SlicePolylog

#print axioms SlicePolylog.split_real
#print axioms SlicePolylog.split_other
#print axioms SlicePolylog.eval_place
