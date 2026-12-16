import Mathlib

/-!
A rational moment functional for the continuant construction. For a
single matrix of size k+1, annihilate the powers below k and separate
the k-th power. Reversing the rows gives an upper triangular matrix.
-/
open Filter Module
open scoped Classical
noncomputable section
namespace ArtinRegulators.Squares
set_option maxHeartbeats 1500000
variable {F : Type} [Field F] [CharZero F]

namespace Moment

def degree (w : F) := (minpoly ℚ w).natDegree

def powers (w : F) (k : ℕ) := Submodule.span ℚ (Set.range (fun i : Fin k => w ^ i.val))

variable {w v : F} {k : ℕ}

theorem power_mem (w : F) {i k : ℕ} (h : i < k) : w ^ i ∈ powers w k :=
  Submodule.subset_span ⟨⟨i,h⟩,rfl⟩

theorem fresh (h : k < degree w) : w ^ k ∉ powers w k := by
  let f := fun i : Fin (degree w) => w ^ i.val
  have hf : LinearIndependent ℚ f := linearIndependent_pow w
  apply fun hx => hf.notMem_span ⟨k,h⟩ ((Submodule.span_mono (R := ℚ) ?_) hx)
  rintro _ ⟨i,rfl⟩
  refine ⟨⟨i.val,lt_trans i.isLt h⟩,?_,rfl⟩
  exact fun he => (ne_of_lt i.isLt) (congrArg Fin.val he)

theorem last (hw : IsIntegral ℚ w) : w ^ degree w ∈ powers w (degree w) := by
  apply hw.mem_span_pow
  exact ⟨Polynomial.X ^ degree w,by simp⟩

theorem separate (h : k < degree w) (hv : v ≠ 0) :
    ∃ g : Dual ℚ F, g (v * w ^ k) ≠ 0 ∧ ∀ j < k, g (v * w ^ j) = 0 := by
  obtain ⟨f,hf,hz⟩ := (powers w k).exists_dual_map_eq_bot_of_notMem (fresh h) inferInstance
  let g := f.comp (LinearMap.mul ℚ F v⁻¹)
  have e (x : F) : g (v*x) = f x := by simp [g,hv]
  refine ⟨g,by rwa [e],fun j hj => ?_⟩
  have hx : f (w^j) ∈ (powers w k).map f := ⟨w^j,power_mem w hj,rfl⟩
  rw [hz,Submodule.mem_bot] at hx
  exact (e _).trans hx

def gram (g : Dual ℚ F) (w v : F) (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of (fun i j => g (v * w ^ (i.val+j.val)))

theorem witness (h : k < degree w) (hv : v ≠ 0) :
    ∃ g : Dual ℚ F, (gram g w v (k+1)).det ≠ 0 := by
  obtain ⟨g,hg,hz⟩ := separate h hv
  let M := gram g w v (k+1)
  let A := M.submatrix Fin.revPerm id
  have ha (i j : Fin (k+1)) : A i j = g (v * w ^ (k+1-(i.val+1)+j.val)) := rfl
  have ht : A.BlockTriangular id := by
    intro i j hij
    rw [ha]
    apply hz
    change j < i at hij
    omega
  have he : A.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular ht]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [ha,show k+1-(i.val+1)+i.val=k by omega]
    exact hg
  refine ⟨g,fun e => he ?_⟩
  rw [show A = M.submatrix Fin.revPerm id from rfl,Matrix.det_permute,show M.det = 0 from e,
    mul_zero]

end Moment
end ArtinRegulators.Squares
#print axioms ArtinRegulators.Squares.Moment.fresh
#print axioms ArtinRegulators.Squares.Moment.last
#print axioms ArtinRegulators.Squares.Moment.witness
