import GoncharovRoom
import SupportInterpolationPeriod

/-!
# Shifted block totals for a signed coefficient triple

The first two shifts multiply the midpoint products by −c/(2a) and
−c/(2b). The third product is unchanged. Substitution gives the actual
equation and cancels the coefficient in the observed argument.
-/
noncomputable section
open NumberField DirectBox DirectLabels DirectLabels.Groups SlicePeriods
open SliceTop (Face splitTotal)
open SupportGeometry
open scoped Classical
namespace GoncharovFiber
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F] (d : MainData.Coeff F)
    (hd : d.TotallyPositive) {C : Type} [Fintype C] {r : ℕ} (G : Groups C r)
    (t y : Axis F → ℝ) (hy : ∀ i, splitTotal y i ∈ Complex.slitPlane ∧ ‖splitTotal y i‖ < 1)
    (x : C → Coord F) (hx : ∀ f, H G x f = d.targets f + faceCoord F t y f)

private theorem valid_coeff : (d.a:F) ≠ 0 ∧ (d.b:F) ≠ 0 ∧ -(d.c:F) ≠ 0 := by
  have hn : (d.a : F) * (d.b : F) * (d.c : F) ≠ 0 := by exact_mod_cast d.ne
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hn
  exact ⟨(mul_ne_zero_iff.mp hab).1,(mul_ne_zero_iff.mp hab).2,neg_ne_zero.mpr hc⟩

omit [NumberField F] in
theorem place_mul (σ : InfinitePlace F) (a b : mixedEmbedding.mixedSpace F) :
    placeValue F σ (a*b) = placeValue F σ a * placeValue F σ b := by
  unfold placeValue
  split_ifs <;> simp

include hd hy hx

theorem actual_ratio : G.coeffRatio d (expAll F x) = args F y := by
  obtain ⟨ha,_,hc⟩ := valid_coeff F d
  have hc₀ := neg_ne_zero.mp hc
  have hmul : -(d.c:F)/(2*(d.a:F)) * (2*(d.a:F) / -(d.c:F)) = 1 := by field_simp
  funext σ
  rw [coeffRatio,ratio,place_prod_logs,place_prod_logs,← H_a G,← H_c G,hx,hx,
    d.targets_c,zero_add,exp_add,place_mul,d.targets_a_place hd]
  change (σ.embedding _ * placeValue F σ (faceExp F t y .a)) /
    (2 * placeValue F σ (faceExp F t y .c)) * σ.embedding _ = _
  rw [exp_a F t y hy,exp_c,mul_div_assoc]
  have hcan : (2 * Complex.exp (args F t σ) * args F y σ) /
      (2 * Complex.exp (args F t σ)) = args F y σ :=
    mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
  rw [hcan,mul_right_comm,← map_mul,hmul,map_one,one_mul]

theorem actual_equation : G.fullEquation d (expAll F x) = 0 := by
  obtain ⟨ha,hb,_⟩ := valid_coeff F d
  have ha' : (d.a:F) * (-(d.c:F)/(2*(d.a:F))) = -(d.c:F)/2 := by field_simp
  have hb' : (d.b:F) * (-(d.c:F)/(2*(d.b:F))) = -(d.c:F)/2 := by field_simp
  have hc' : mixedEmbedding F (-(d.c:F)/2) * 2 = -mixedEmbedding F (d.c:F) := by
    rw [← map_ofNat (mixedEmbedding F) 2,← map_mul,div_mul_cancel₀ _ (by norm_num),map_neg]
  unfold fullEquation expAll
  rw [← exp_sum,← exp_sum,← exp_sum,← H_a G,← H_b G,← H_c G,hx,hx,hx,
    d.targets_c,zero_add,exp_add,exp_add,d.targets_a_exp hd,d.targets_b_exp hd]
  unfold RealShift.embed
  rw [← mul_assoc,← mul_assoc (mixedEmbedding F (d.b:F)),← map_mul,← map_mul,ha',hb',← mul_add]
  rw [show TileApprox.chart F (localChart F (faceCoord F t y .a)) +
      TileApprox.chart F (localChart F (faceCoord F t y .b)) = 2 * faceExp F t y .c
      from exp_eq F t y hy,← mul_assoc,hc',neg_mul,faceExp,neg_add_cancel,map_zero]

end GoncharovFiber
#print axioms GoncharovFiber.actual_ratio
#print axioms GoncharovFiber.actual_equation
