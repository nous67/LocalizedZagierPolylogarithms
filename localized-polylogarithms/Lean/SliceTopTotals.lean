import SliceTopUnique
import SlicePolylogPlace

/-!
# Evaluation in the real coordinates of the three totals

The real face coordinates are the original variables for the coefficient
polynomials. The auxiliary complex pairs occur only in the proof.
-/
noncomputable section
open MvPolynomial SliceAnalytic PeriodCriterion
open scoped ComplexConjugate Classical
namespace SliceTop
set_option maxHeartbeats 2400000

variable {R B : Type*} {N : ℕ}

def paired (z : Axis R B → ℂ) : Prop :=
  (∀ i, conj (z (.inl i)) = z (.inl i)) ∧
    ∀ j, z (.inr (j,true)) = conj (z (.inr (j,false)))

theorem split_paired (y : Axis R B → ℝ) : paired (splitTotal y) := by
  constructor
  · intro i
    simp [splitTotal,splitPoly]
  · intro j
    simp [splitTotal,splitPoly,sub_eq_add_neg]

theorem paired.one_sub {z : Axis R B → ℂ} (h : paired z) : paired (fun i => 1-z i) := by
  constructor
  · intro i
    rw [map_sub,map_one,h.1]
  · intro j
    simp only [map_sub,map_one,h.2]

def components (z : Axis R B → ℂ) : Axis R B → ℝ
  | .inl i => (z (.inl i)).re
  | .inr (j,false) => (z (.inr (j,false))).re
  | .inr (j,true) => (z (.inr (j,false))).im

theorem split_components {z : Axis R B → ℂ} (h : paired z) : splitTotal (components z) = z := by
  funext i
  rcases i with i|⟨j,_|_⟩
  · simpa [splitTotal,splitPoly,components] using Complex.conj_eq_iff_re.mp (h.1 i)
  · simp only [splitTotal,splitPoly,components,map_add,map_mul,eval_C,eval_X]
    rw [mul_comm,Complex.re_add_im]
  · simp only [splitTotal,splitPoly,components,map_sub,map_mul,eval_C,eval_X]
    rw [h.2]
    apply Complex.ext <;> simp

theorem split_add (x y : Axis R B → ℝ) (i : Axis R B) :
    splitTotal (x+y) i = splitTotal x i + splitTotal y i := by
  rcases i with i|⟨j,_|_⟩ <;> simp [splitTotal,splitPoly] <;> ring

def twiceLog (z : Axis R B → ℂ) := components (fun j => Complex.log (2 * z j))

theorem split_log {z : Axis R B → ℂ} (h : paired z)
    (hs : ∀ j, z j ∈ Complex.slitPlane) (i : Axis R B) :
    splitTotal (twiceLog z) i = (Real.log 2 : ℂ) + Complex.log (z i) := by
  have he (j : Axis R B) : Complex.log (2 * z j) =
      (Real.log 2 : ℂ) + Complex.log (z j) := by
    simpa only [Complex.ofReal_ofNat] using
      Complex.log_ofReal_mul (by norm_num : (0:ℝ) < 2) (Complex.slitPlane_ne_zero (hs j))
  have hp : paired (fun j => Complex.log (2 * z j)) := by
    constructor
    · intro j
      dsimp only
      rw [he,map_add,Complex.conj_ofReal,← SlicePolylog.conj_log (hs _),h.1]
    · intro j
      dsimp only
      rw [he,he,map_add,Complex.conj_ofReal,h.2,SlicePolylog.conj_log (hs _)]
  rw [twiceLog,split_components hp]
  exact he i

/-- Face c is the free total. Faces a and b add their base points and
the real coordinates of the logarithms of 2x and 2(1-x), respectively. -/
def faceValues (a b t y : Axis R B → ℝ) : Face → Axis R B → ℝ
  | .a => t + a + twiceLog (splitTotal y)
  | .b => t + b + twiceLog (fun i => 1 - splitTotal y i)
  | .c => t

def realTotals (a b t y : Axis R B → ℝ) (u : Axis R B × Face) : ℂ :=
  faceValues a b t y u.2 u.1

def shifted (a : Axis R B → ℝ) (i : Axis R B) : ℂ := splitTotal a i + (Real.log 2 : ℂ)

theorem split_face (a b t y : Axis R B → ℝ)
    (hy : ∀ i, splitTotal y i ∈ Complex.slitPlane ∧ ‖splitTotal y i‖ < 1) (u : Axis R B × Face) :
    values (shifted a) (shifted b) (splitTotal t) (point N (splitTotal y)) u =
      splitTotal (faceValues a b t y u.2) u.1 := by
  rcases u with ⟨i,_|_|_⟩
  · simp only [values,point_log,faceValues,split_add,shifted,Algebra.algebraMap_self,
      RingHom.id_apply,split_log (split_paired y) (fun j => (hy j).1)]
    ring
  · simp only [values,point_chain,faceValues,split_add,shifted,Algebra.algebraMap_self,
      RingHom.id_apply,split_log (split_paired y).one_sub
        (fun j => SlicePolylog.one_sub_slit (hy j).2),Fin.val_zero,zero_add,
      polylog_one (hy i).2]
    ring
  · rfl

theorem merge_split (x : Face → Axis R B → ℝ) (u : Axis R B × Face) :
    eval (fun v : Axis R B × Face => splitTotal (x v.2) v.1) (mergePoly u) =
      (x u.2 u.1 : ℂ) := by
  rcases u with ⟨i|⟨j,_|_⟩,s⟩
  · simp [mergePoly,splitTotal,splitPoly]
  · simp only [mergePoly,splitTotal,splitPoly,map_mul,map_add,map_sub,eval_C,eval_X]
    field_simp
    ring
  · simp only [mergePoly,splitTotal,splitPoly,map_mul,map_add,map_sub,eval_C,eval_X]
    field_simp
    ring

theorem eval_totals (N : ℕ) (a b t y : Axis R B → ℝ)
    (hy : ∀ i, splitTotal y i ∈ Complex.slitPlane ∧ ‖splitTotal y i‖ < 1)
    (P : Totals (Axis R B) ℂ) :
    eval (values (shifted a) (shifted b) (splitTotal t) (point N (splitTotal y)))
      (bind₁ mergePoly P) = eval (realTotals a b t y) P := by
  let v := values (shifted a) (shifted b) (splitTotal t) (point N (splitTotal y))
  have he : eval v ∘ mergePoly = realTotals a b t y := by
    have hv : v = fun u => splitTotal (faceValues a b t y u.2) u.1 :=
      funext (split_face a b t y hy)
    rw [hv]
    exact funext (merge_split (faceValues a b t y))
  change eval v (eval₂ C mergePoly P) = _
  rw [← eval_assoc,he]

end SliceTop
#print axioms SliceTop.split_log
#print axioms SliceTop.split_face
#print axioms SliceTop.merge_split
#print axioms SliceTop.eval_totals
