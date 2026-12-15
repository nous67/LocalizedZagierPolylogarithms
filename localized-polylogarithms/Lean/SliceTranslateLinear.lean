import PairWeakComponent
import DirectBoxBalance
import FiniteANOVASolution
import SliceShift

/-!
# Linear form of the logarithmic shift

Subtraction of a logarithmic vector b acts on integral-basis
coordinates by the invertible multiplier exp(-b). Zero group sums
preserve the entire residual, at every radius and in all coordinates.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open GlobalSieve MainData DirectLabels DirectLabels.Groups FiniteANOVA DirectBox
open scoped Classical Topology
namespace SliceTranslate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 320

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}

def mult (b : Coord F) : Vec F →L[ℝ] Vec F :=
  (TileApprox.chart F).symm.toContinuousLinearMap.comp
    ((HeadGeometry.multiplication F (TileApprox.chart F (localChart F b))).comp
      (TileApprox.chart F).toContinuousLinearMap)

theorem chart_mult (b : Coord F) (x : Vec F) :
    TileApprox.chart F (mult b x) =
      TileApprox.chart F (localChart F b) * TileApprox.chart F x :=
  (TileApprox.chart F).apply_symm_apply _

def subtract (b : Coord F) : Vec F ≃L[ℝ] Vec F where
  toFun := mult (-b)
  invFun := mult b
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    apply (TileApprox.chart F).injective
    rw [chart_mult,chart_mult,← mul_assoc,← exp_add,add_neg_cancel,chart_zero,one_mul]
  right_inv x := by
    apply (TileApprox.chart F).injective
    rw [chart_mult,chart_mult,← mul_assoc,← exp_add,neg_add_cancel,chart_zero,one_mul]
  continuous_toFun := (mult (-b)).continuous
  continuous_invFun := (mult b).continuous

theorem subtract_log (b : Coord F) (x : Vec F) (hx : x ∈ box F) :
    subtract b x = localChart F (logs F x - b) := by
  apply (TileApprox.chart F).injective
  rw [sub_eq_add_neg,add_comm,exp_add,chart_logs F hx]
  exact chart_mult (-b) x

variable (e : Fin k ↪ Fin m) (c : Fin m → Vec F) (b : Fin m → Coord F)

def inject (x : Fin k → Vec F) (j : Fin m) := if h : ∃ i, e i = j then x h.choose else c j

theorem inject_cont : Continuous (inject e c) := by
  apply continuous_pi
  intro j
  unfold inject
  split
  · exact continuous_apply _
  · exact continuous_const

theorem inject_at (x : Fin k → Vec F) (i : Fin k) : inject e c x (e i) = x i := by
  have he : ∃ j, e j = e i := ⟨i,rfl⟩
  rw [inject,dif_pos he,e.injective he.choose_spec]

theorem inject_fixed (x : Fin k → Vec F) (j : Fin m) (hj : j ∈ fixedSet e) :
    inject e c x j = c j := by
  exact dif_neg fun ⟨i,hi⟩ => (mem_sdiff.mp hj).2 (mem_map.mpr ⟨i,mem_univ _,hi⟩)

theorem split_index (j : Fin m) : j ∈ fixedSet e ∨ ∃ i, e i = j := by
  by_cases hi : ∃ i, e i = j
  · exact Or.inr hi
  · exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,fun h => by
      obtain ⟨i,_,hi'⟩ := mem_map.mp h
      exact hi ⟨i,hi'⟩⟩)

def linear : (Fin k → Vec F) ≃L[ℝ] (Fin k → Vec F) :=
  ContinuousLinearEquiv.piCongrRight (M:=fun _ => Vec F) (N:=fun _ => Vec F)
    (fun i => subtract (b (e i)))

theorem product (hb : ∀ i ∈ fixedSet e, b i = 0) (A : Finset (Fin m))
    (hA : ∑ i ∈ A, b i = 0) (x : Fin k → Vec F) :
    (∏ j ∈ A, TileApprox.chart F (inject e c (linear e b x) j)) =
      ∏ j ∈ A, TileApprox.chart F (inject e c x j) := by
  have h (j) : TileApprox.chart F (inject e c (linear e b x) j) =
      TileApprox.chart F (localChart F (-b j)) * TileApprox.chart F (inject e c x j) := by
    rcases split_index e j with hj | ⟨i,rfl⟩
    · rw [inject_fixed e c _ _ hj,inject_fixed e c _ _ hj,hb j hj,neg_zero,chart_zero,one_mul]
    · rw [inject_at,inject_at]
      exact chart_mult _ _
  rw [prod_congr rfl (fun i _ => h i),prod_mul_distrib,← exp_sum F A (fun i => -b i),
    sum_neg_distrib,hA,neg_zero,chart_zero,one_mul]

variable (G : Groups (Fin m) (4*N+2)) (d : Coeff F)
def distance (x : Fin k → Vec F) := dist (G.fullEquation d (inject e c x)) 0

theorem distance_cont : Continuous (distance e c G d) :=
  ((G.fullEquation_continuous d).comp (inject_cont e c)).dist continuous_const

theorem distance_shift (t : SliceShift.shifts G (fixedSet e) (Coord F)) (x : Fin k → Vec F) :
    distance e c G d (linear e t.val x) = distance e c G d x := by
  obtain ⟨h,ha,hb,hc⟩ := t.property
  unfold distance fullEquation
  rw [product e c _ h G.a ha,product e c _ h G.b hb,product e c _ h G.c hc]

end SliceTranslate
#print axioms SliceTranslate.subtract_log
#print axioms SliceTranslate.distance_shift
