import Midpoint
import SliceAnalyticChainCharts
import SliceAnalyticChainTests
import SliceTranslateRatio

/-!
# Recovering the archimedean ratios from the three logarithmic totals

Choose the base shifts equal to zero. The exponentials of the first
two faces have factors 2x and 2(1-x), respectively, relative to the
third face. Consequently any labels having these totals solve the
midpoint equation and recover the prescribed argument at each place.
-/
noncomputable section
open NumberField DirectBox DirectLabels DirectLabels.Groups SliceShift
open SliceTop (Face faceValues splitTotal)
open scoped Classical
namespace SlicePeriods
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3400
variable (F : Type) [Field F] [NumberField F]

def faceCoord (t y : Axis F → ℝ) (s : Face) : Coord F :=
  (flatten F).symm (faceValues 0 0 t y s)

def faceExp (t y : Axis F → ℝ) (s : Face) :=
  TileApprox.chart F (localChart F (faceCoord F t y s))

theorem place_exp (σ : InfinitePlace F) (x : Coord F) :
    placeValue F σ (TileApprox.chart F (localChart F x)) =
      Complex.exp (args F (flatten F x) σ) := by
  rw [args_flatten,chart_box]
  by_cases h : σ.IsReal
  · simp only [placeValue,dif_pos h,Complex.ofReal_exp]
    rfl
  · rw [placeValue,dif_neg h,placeValue,dif_neg h]
    rfl

theorem exp_face (σ : InfinitePlace F) (t y : Axis F → ℝ) (s : Face) :
    placeValue F σ (faceExp F t y s) = Complex.exp (args F (faceValues 0 0 t y s) σ) := by
  rw [faceExp,place_exp,faceCoord,ContinuousLinearEquiv.apply_symm_apply]

theorem exp_c (σ : InfinitePlace F) (t y : Axis F → ℝ) :
    placeValue F σ (faceExp F t y .c) = Complex.exp (args F t σ) :=
  exp_face F σ t y .c

variable (t y : Axis F → ℝ) (hy : ∀ i, splitTotal y i ∈ Complex.slitPlane ∧ ‖splitTotal y i‖ < 1)

private theorem exp_shift (u z : ℂ) (hz : z ∈ Complex.slitPlane) :
    Complex.exp (u + ((Real.log 2:ℂ) + Complex.log z)) = 2 * Complex.exp u * z := by
  rw [Complex.exp_add,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hz),
    ← Complex.ofReal_exp,Real.exp_log (by norm_num : (0:ℝ) < 2),Complex.ofReal_ofNat]
  ring

include hy

theorem exp_a (σ : InfinitePlace F) :
    placeValue F σ (faceExp F t y .a) = 2 * Complex.exp (args F t σ) * args F y σ := by
  rw [exp_face,faceValues,add_zero]
  unfold args
  rw [SliceTop.split_add,SliceTop.split_log (SliceTop.split_paired y) (fun j => (hy j).1)]
  exact exp_shift _ _ (hy _).1

theorem exp_b (σ : InfinitePlace F) :
    placeValue F σ (faceExp F t y .b) = 2 * Complex.exp (args F t σ) * (1 - args F y σ) := by
  rw [exp_face,faceValues,add_zero]
  unfold args
  have hs (j) := SlicePolylog.one_sub_slit (hy j).2
  rw [SliceTop.split_add,SliceTop.split_log (SliceTop.split_paired y).one_sub hs]
  exact exp_shift _ _ (hs _)

theorem exp_eq :
    faceExp F t y .a + faceExp F t y .b = 2 * faceExp F t y .c := by
  have he (σ : InfinitePlace F) :
      placeValue F σ (faceExp F t y .a) + placeValue F σ (faceExp F t y .b) =
        2 * placeValue F σ (faceExp F t y .c) := by
    rw [exp_a F t y hy,exp_b F t y hy,exp_c]
    ring
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · apply Complex.ofReal_injective
    simpa only [placeValue,dif_pos i.property,Prod.fst_add,Pi.add_apply,Prod.fst_mul,
      Pi.mul_apply,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat] using he i.val
  · have hn := InfinitePlace.not_isReal_iff_isComplex.mpr i.property
    simpa only [placeValue,dif_neg hn,Prod.snd_add,Pi.add_apply,Prod.snd_mul,Pi.mul_apply] using he i.val

variable {C : Type} [Fintype C] {r : ℕ} (G : Groups C r) (x : C → Coord F)
    (ha : ∑ i ∈ G.a, x i = faceCoord F t y .a)
    (hb : ∑ i ∈ G.b, x i = faceCoord F t y .b)
    (hc : ∑ i ∈ G.c, x i = faceCoord F t y .c)

include ha hc in
theorem actual_ratio : G.ratio F (expAll F x) = args F y := by
  funext σ
  rw [ratio,place_prod_logs,place_prod_logs,ha,hc]
  change placeValue F σ (faceExp F t y .a) / (2 * placeValue F σ (faceExp F t y .c)) = _
  rw [exp_a F t y hy,exp_c,div_eq_iff (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)),mul_comm]

include ha hb hc in
theorem actual_equation :
    G.fullEquation (Midpoint.coeff F) (expAll F x) = 0 := by
  unfold fullEquation expAll
  rw [← exp_sum,← exp_sum,← exp_sum,ha,hb,hc]
  simp only [Midpoint.coeff,RealShift.embed,map_one,map_neg,map_ofNat,one_mul,neg_mul]
  rw [show TileApprox.chart F (localChart F (faceCoord F t y .a)) +
      TileApprox.chart F (localChart F (faceCoord F t y .b)) = 2 * faceExp F t y .c from exp_eq F t y hy]
  rw [faceExp,add_neg_cancel,map_zero]

end SlicePeriods
#print axioms SlicePeriods.exp_a
#print axioms SlicePeriods.exp_b
#print axioms SlicePeriods.exp_eq
#print axioms SlicePeriods.actual_ratio
#print axioms SlicePeriods.actual_equation
