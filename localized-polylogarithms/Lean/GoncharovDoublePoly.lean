import GoncharovPolyInversion
import GoncharovSignFinal

/-!
# Doubling for formal classical symbols in every weight at least two

The five-term equation provides the base case. In the induction, the
logarithm of a square contributes the next factor of two to the full cut.
The difference specializing along t ↦ tx therefore has zero full cut and
its value at t = 0 vanishes. Only the rational coefficient space needs
division by two.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 3800

variable (F : Type) [Field F]

private theorem w_double (s : ℚ) (L : Full.G F) (A B : Space (W F)) :
    w F (L+L) (s • (A+B)) = (2*s) • (w F L A + w F L B) := by
  have hL : ((0,L+L) : Full.V (W F)) = (2:ℚ) • (0,L) := by
    rw [two_smul]
    exact Prod.ext (zero_add _).symm rfl
  have hT : ((s • (A+B),0) : Full.V (W F)) = s • ((A,0)+(B,0)) :=
    Prod.ext rfl (by simp)
  simp only [w,hL,hT,Full.wedge,TensorProduct.smul_tmul_smul,mul_comm s (2:ℚ),
    TensorProduct.add_tmul,TensorProduct.tmul_add]
  simp only [smul_add,smul_sub]
  abel

private theorem path_res_sq (a x : F) :
    res (finiteResidue a) ((dilogPath 0 x)^2) =
      (res (finiteResidue a) (dilogPath 0 x))^2 := by
  rw [sq,sq,res_mul _ (dilogPath_mem a 0 x) (dilogPath_mem a 0 x)]

private theorem path_res_neg (a x : F) :
    res (finiteResidue a) (-(dilogPath 0 x)) =
      -(res (finiteResidue a) (dilogPath 0 x)) := by
  have hm := dilogPath_mem a 0 x
  apply eq_neg_of_add_eq_zero_left
  rw [← res_add _ ((finiteRing a).toSubring.neg_mem hm) hm,neg_add_cancel,res_zero]

variable [Infinite F]

private theorem double_step (m : ℕ) (x : F) (hx : x ≠ 0)
    (ih : (formal F).poly (m+2) (x^2) =
      (2:ℚ)^(m+1) • ((formal F).poly (m+2) x + (formal F).poly (m+2) (-x))) :
    Full.descend (W F) (fullCompatible F) ((formal F).poly (m+3) (x^2) -
      (2:ℚ)^(m+2) • ((formal F).poly (m+3) x + (formal F).poly (m+3) (-x))) = 0 := by
  have hl : Full.log (x^2) = Full.log x + Full.log x := by rw [sq,Full.log_mul hx hx]
  rw [map_sub,map_smul,map_add,fullCut_poly_step _ m _ (pow_ne_zero _ hx),
    fullCut_poly_step _ m _ hx,fullCut_poly_step _ m _ (neg_ne_zero.mpr hx),
    hl,Full.log_neg,ih,w_double,pow_succ' (2:ℚ) (m+1),← neg_add,smul_neg,sub_self]

local instance doubleRatFuncInfinite : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

theorem formal_poly_double (m : ℕ) (x : F) :
    (formal F).poly (m+2) (x^2) =
      (2:ℚ)^(m+1) • ((formal F).poly (m+2) x + (formal F).poly (m+2) (-x)) := by
  induction m generalizing F with
  | zero =>
    simpa using (formal_five F).square_distribution (formal_poly_zero F) (formal_poly_one F) x
  | succ m ih =>
    by_cases hx : x = 0
    · simp [hx,formal_poly_at_zero]
    let z := dilogPath 0 x
    have hn : z ≠ 0 := by
      intro he
      have ht : res (finiteResidue (1:F)) z = x := dilogPath_one 0 x
      rw [he,res_zero] at ht
      exact hx ht.symm
    let y := (affine (RatFunc F)).poly (m+3) (z^2) - (2:ℚ)^(m+2) •
      ((affine (RatFunc F)).poly (m+3) z + (affine (RatFunc F)).poly (m+3) (-z))
    have hy : y ∈ (affine (RatFunc F)).weights (m+3) := by
      have hm (u : RatFunc F) := (affine (RatFunc F)).poly_mem_weights (m+3) u (by omega)
      exact Submodule.sub_mem _ (hm _) (Submodule.smul_mem _ _ (Submodule.add_mem _ (hm _) (hm _)))
    have hd : Full.descend (W (RatFunc F)) (fullCompatible (RatFunc F))
        (bar (RatFunc F) y) = 0 := by
      unfold y
      rw [map_sub,map_smul,map_add,bar_poly,bar_poly,bar_poly]
      exact double_step (RatFunc F) m z hn (ih (RatFunc F) z)
    have he := diff_of_full F (m+2) y hy hd
    simp only [y,z,map_sub,map_smul,map_add,atPoint_poly,bar_poly,path_res_sq,path_res_neg,
      dilogPath_zero,dilogPath_one,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,
      formal_poly_at_zero,add_zero,smul_zero,sub_zero] at he
    exact sub_eq_zero.mp he.symm

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.formal_poly_double
