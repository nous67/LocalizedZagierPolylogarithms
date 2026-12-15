import SlopeCount
import TorusMultiply

/-!
# Lifting real dual coordinates to the archimedean places

The trace-dual basis converts integer coordinate corrections into points
of the inverse different. Multiplication by an algebraic integer acts on
the real dual coordinates through the transpose of its integral matrix.
-/

noncomputable section
open NumberField Finset WeightFive.FourierCount
open scoped Classical
namespace TraceLift
variable (F : Type) [Field F] [NumberField F]

def dualBasis : Module.Basis (Axis F) ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F)

def lift (β : Axis F → ℝ) (v : InfinitePlace F) : ℂ :=
  ∑ i, (β i : ℂ) * v.embedding (dualBasis F i)

def lattice (n : Axis F → ℤ) : F := ∑ i, (n i : F) * dualBasis F i

def transpose (a : 𝓞 F) (β : Axis F → ℝ) (i : Axis F) : ℝ :=
  ∑ j, (coords F (a * RingOfIntegers.basis F i) j : ℝ) * β j

def width := ∑ v : InfinitePlace F, ∑ i, ‖v.embedding (dualBasis F i)‖

theorem width_nonneg : 0 ≤ width F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

/-- The trace against a dual basis vector extracts an integral coordinate. -/
theorem trace_coord (i : Axis F) (a : 𝓞 F) :
    Algebra.trace ℚ F (dualBasis F i * algebraMap (𝓞 F) F a) = (coords F a i : ℚ) := by
  rw [← Algebra.traceForm_apply, dualBasis, LinearMap.BilinForm.dualBasis, Module.Basis.map_apply,
    ← LinearMap.BilinForm.toDual_def (traceForm_nondegenerate ℚ F),
    LinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply, integralBasis_repr_apply]
  change _ = ((RingOfIntegers.basis F).equivFun a i : ℚ)
  rw [Module.Basis.equivFun_apply]
  simp

theorem basis_mem (i : Axis F) : dualBasis F i ∈ SlopeCount.dual F := by
  rw [SlopeCount.mem_dual]
  intro a
  rw [trace_coord]
  exact ⟨coords F a i,by simp⟩

theorem lattice_mem (n : Axis F → ℤ) : lattice F n ∈ SlopeCount.dual F := by
  refine (SlopeCount.dual F).sum_mem fun i _ => ?_
  rw [← zsmul_eq_mul]
  exact (SlopeCount.dual F).zsmul_mem (basis_mem F i) (n i)

theorem embedding_lattice (n : Axis F → ℤ) (v : InfinitePlace F) :
    v.embedding (lattice F n) = lift F (fun i => (n i : ℝ)) v := by
  simp only [lattice, lift, map_sum, map_mul, map_intCast, Complex.ofReal_intCast]

/-- The coordinates given by rational traces lift back to the original element. -/
theorem eval (θ : F) (v : InfinitePlace F) :
    lift F (fun i => (Algebra.trace ℚ F
      (θ * algebraMap (𝓞 F) F (RingOfIntegers.basis F i)) : ℝ)) v = v.embedding θ := by
  conv_rhs => rw [← (dualBasis F).sum_repr θ, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul]
  congr 1
  simp only [dualBasis, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply,
    integralBasis_apply, Complex.ofReal_ratCast]
  exact (map_ratCast v.embedding _).symm

private theorem matrix (a : 𝓞 F) (j : Axis F) (v : InfinitePlace F) :
    ∑ i, (coords F (a * RingOfIntegers.basis F i) j : ℂ) * v.embedding (dualBasis F i) =
    v.embedding (algebraMap (𝓞 F) F a) * v.embedding (dualBasis F j) := by
  rw [← map_mul, ← eval F]
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [mul_comm (algebraMap (𝓞 F) F a), mul_assoc, ← map_mul, trace_coord]
  simp

/-- The transpose action on frequencies agrees with field multiplication. -/
theorem lift_transpose (a : 𝓞 F) (β : Axis F → ℝ) (v : InfinitePlace F) :
    lift F (transpose F a β) v = v.embedding (algebraMap (𝓞 F) F a) * lift F β v := by
  simp only [lift, transpose, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, ← matrix F, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem lip (β γ : Axis F → ℝ) (v : InfinitePlace F) :
    ‖lift F β v - lift F γ v‖ ≤ width F * ‖β - γ‖ := by
  have hv : (∑ i, ‖v.embedding (dualBasis F i)‖) ≤ width F :=
    single_le_sum (f := fun w : InfinitePlace F => ∑ i, ‖w.embedding (dualBasis F i)‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ v)
  rw [lift, lift, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (β - γ) i) (norm_nonneg _)

end TraceLift
#print axioms TraceLift.width_nonneg
#print axioms TraceLift.trace_coord
#print axioms TraceLift.basis_mem
#print axioms TraceLift.lattice_mem
#print axioms TraceLift.embedding_lattice
#print axioms TraceLift.eval
#print axioms TraceLift.lift_transpose
#print axioms TraceLift.lip
