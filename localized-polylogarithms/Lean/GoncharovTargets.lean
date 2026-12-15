import GoncharovPowers
import SliceTopComparison
import DirectBox

/-!
# Logarithmic targets for a positive coefficient triple

The third face stays at zero. At each complex place the principal
argument of each ratio is chosen separately, so the imaginary part
of every target has absolute value at most π.
-/
noncomputable section
open NumberField DirectBox DirectLabels.Groups
namespace MainData.Coeff
variable {F : Type} [Field F] [NumberField F] (d : MainData.Coeff F)

def targetLog (x : F) : Coord F :=
  (fun v => Real.log (InfinitePlace.embedding_of_isReal v.property x),
   fun v => Complex.equivRealProdCLM (Complex.log (v.val.embedding x)))

omit [NumberField F] in
theorem targetLog_angle (x : F) (v : CPlace F) :
    |((targetLog x).2 v).2| ≤ Real.pi := by
  change |(Complex.log (v.val.embedding x)).im| ≤ Real.pi
  rw [Complex.log_im]
  exact Complex.abs_arg_le_pi _

theorem targetLog_exp (x : F) (hx : x ≠ 0) (hr : ∀ σ : F →+* ℝ, 0 < σ x) :
    TileApprox.chart F (localChart F (targetLog x)) = mixedEmbedding F x := by
  rw [chart_box]
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · exact Real.exp_log (hr (InfinitePlace.embedding_of_isReal v.property))
  · simp only [targetLog,ContinuousLinearEquiv.symm_apply_apply,
      mixedEmbedding.mixedEmbedding_apply_isComplex]
    exact Complex.exp_log ((map_ne_zero _).mpr hx)

def targets : SliceTop.Face → Coord F
  | .a => targetLog (-(d.c:F)/(2*(d.a:F)))
  | .b => targetLog (-(d.c:F)/(2*(d.b:F)))
  | .c => 0

theorem targets_angle (i : SliceTop.Face) (v : CPlace F) :
    |((d.targets i).2 v).2| ≤ Real.pi := by
  cases i
  · exact targetLog_angle _ _
  · exact targetLog_angle _ _
  · simpa only [targets,Prod.snd_zero,Pi.zero_apply,abs_zero] using Real.pi_pos.le

@[simp] theorem targets_c : d.targets .c = 0 := rfl

private theorem nonzero_abc : (d.a:F) ≠ 0 ∧ (d.b:F) ≠ 0 ∧ -(d.c:F) ≠ 0 := by
  have hn : (d.a : F) * (d.b : F) * (d.c : F) ≠ 0 := by exact_mod_cast d.ne
  obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
  exact ⟨ha,hb,neg_ne_zero.mpr hc⟩

theorem targets_a_exp (hd : d.TotallyPositive) :
    TileApprox.chart F (localChart F (d.targets .a)) = mixedEmbedding F (-(d.c:F)/(2*(d.a:F))) := by
  obtain ⟨ha,_,hc⟩ := nonzero_abc d
  apply targetLog_exp _ (div_ne_zero hc (mul_ne_zero (by norm_num) ha))
  intro σ
  rw [map_div₀,map_mul,map_ofNat]
  exact div_pos (hd σ).2.2 (mul_pos (by norm_num) (hd σ).1)

theorem targets_b_exp (hd : d.TotallyPositive) :
    TileApprox.chart F (localChart F (d.targets .b)) = mixedEmbedding F (-(d.c:F)/(2*(d.b:F))) := by
  obtain ⟨_,hb,hc⟩ := nonzero_abc d
  apply targetLog_exp _ (div_ne_zero hc (mul_ne_zero (by norm_num) hb))
  intro σ
  rw [map_div₀,map_mul,map_ofNat]
  exact div_pos (hd σ).2.2 (mul_pos (by norm_num) (hd σ).2.1)

theorem targets_c_exp :
    TileApprox.chart F (localChart F (d.targets .c)) = 1 := chart_zero F

omit [NumberField F] in
theorem place_mixed (σ : InfinitePlace F) (x : F) :
    placeValue F σ (mixedEmbedding F x) = σ.embedding x := by
  unfold placeValue
  split_ifs with h
  · rw [mixedEmbedding.mixedEmbedding_apply_isReal,InfinitePlace.embedding_of_isReal_apply]
  · rw [mixedEmbedding.mixedEmbedding_apply_isComplex]

theorem targets_a_place (hd : d.TotallyPositive) (σ : InfinitePlace F) :
    placeValue F σ (TileApprox.chart F (localChart F (d.targets .a))) =
      σ.embedding (-(d.c:F)/(2*(d.a:F))) := by
  rw [d.targets_a_exp hd,place_mixed]

theorem targets_b_place (hd : d.TotallyPositive) (σ : InfinitePlace F) :
    placeValue F σ (TileApprox.chart F (localChart F (d.targets .b))) =
      σ.embedding (-(d.c:F)/(2*(d.b:F))) := by
  rw [d.targets_b_exp hd,place_mixed]

theorem targets_c_place (σ : InfinitePlace F) :
    placeValue F σ (TileApprox.chart F (localChart F (d.targets .c))) = 1 := by
  rw [d.targets_c_exp,← map_one (mixedEmbedding F),place_mixed,map_one]

end MainData.Coeff
#print axioms MainData.Coeff.targets_a_exp
#print axioms MainData.Coeff.targets_b_exp
#print axioms MainData.Coeff.targets_angle
#print axioms MainData.Coeff.targets_a_place
#print axioms MainData.Coeff.targets_b_place
#print axioms MainData.Coeff.targets_c_place
