import ZagierBasis
import ZagierSplit

/-!
# Selection of integral cycles by duality

A functional vanishing on the periods of every integral cycle factors
additively through the boundary. Evaluating this factorization on the
unit columns allows the separation hypothesis to rule it out. We obtain
a determinant of actual integral cycles with the specified rational ratio.
-/
noncomputable section
open Module
namespace ZagierBasis
set_option maxHeartbeats 1100000
variable {I X D : Type} [Fintype I] [DecidableEq I] [Fintype X] [AddCommGroup D]

def combine (d : X → D) : (X → ℤ) →+ D where
  toFun z := ∑ x, z x • d x
  map_zero' := by simp
  map_add' z w := by simp [add_smul,Finset.sum_add_distrib]

theorem combine_unit (d : X → D) (x : X) [DecidableEq X] :
    combine d (Pi.single x 1) = d x := by
  change ∑ y, ((Pi.single x (1:ℤ) : X → ℤ) y) • d y = d x
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hne
    rw [Pi.single_eq_of_ne hne,zero_smul]
  · simp

variable (d : X → D) (v : X → I → ℝ)

omit [DecidableEq I] [Fintype I] in
theorem cycle_separation
    (h : ∀ L : Module.Dual ℝ (I → ℝ), ∀ g : D →+ ℝ,
      (∀ x, L (v x) = g (d x)) → L = 0)
    (L : Module.Dual ℝ (I → ℝ))
    (hL : ∀ z : (combine d).ker, L (combine v z.val) = 0) : L = 0 := by
  classical
  obtain ⟨g,hg⟩ := ZagierSplit.factor (combine d) (L.toAddMonoidHom.comp (combine v))
    (fun z hz => hL ⟨z,hz⟩)
  apply h L g
  intro x
  have he : L (combine v (Pi.single x 1)) = g (combine d (Pi.single x 1)) :=
    hg (Pi.single x 1)
  rwa [combine_unit,combine_unit] at he

theorem cycle_det (z : I → X → ℤ) :
    (Pi.basisFun ℝ I).det (fun j => combine v (z j)) =
      (Matrix.of fun i j => ∑ x, (z j x : ℝ) * v x i).det := by
  rw [Basis.det_apply]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply,combine,Finset.sum_apply]

theorem select (b : Basis I ℝ (I → ℝ))
    (hq : ∀ z : X → ℤ, (∑ x, z x • d x) = 0 → ∀ i, ∃ q : ℚ,
      b.coord i (∑ x, z x • v x) = (q:ℝ))
    (h : ∀ L : Module.Dual ℝ (I → ℝ), ∀ g : D →+ ℝ,
      (∀ x, L (v x) = g (d x)) → L = 0) :
    ∃ z : I → X → ℤ, (∀ j, (∑ x, z j x • d x) = 0) ∧
      (Matrix.of fun i j => ∑ x, (z j x:ℝ) * v x i).det ≠ 0 ∧
      ∃ a : ℚ, a ≠ 0 ∧ (Pi.basisFun ℝ I).det (fun i => b i) =
        (a:ℝ) * (Matrix.of fun i j => ∑ x, (z j x:ℝ) * v x i).det := by
  let p := (combine v).comp (combine d).ker.subtype
  obtain ⟨z,hz,a,ha,he⟩ := compare p (cycle_separation d v h) b
    (fun y => hq y.val y.property)
  refine ⟨fun j => (z j).val,fun j => (z j).property,?_,a,ha,?_⟩
  · rw [← cycle_det]
    exact hz
  · rw [← cycle_det]
    exact he

end ZagierBasis
#print axioms ZagierBasis.cycle_separation
#print axioms ZagierBasis.cycle_det
#print axioms ZagierBasis.select
