import GoncharovPolySpecialize

/-!
# Inversion in all weights for the formal specialization quotient

The induction runs over all infinite fields so it applies to the
rational function field in the next step. A path from zero to x makes
the inversion difference vanish at its first endpoint, in both parities.
-/
noncomputable section
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 3900

variable (F : Type) [Field F]

private theorem w_inverse (s : ℚ) (L : Full.G F) (T : Space (W F)) :
    w F (-L) (s • T) = (-s) • w F L T := by
  have hL : ((0,-L) : Full.V (W F)) = -(0,L) := Prod.ext neg_zero.symm rfl
  have hT : ((s • T,0) : Full.V (W F)) = s • (T,0) := Prod.ext rfl (smul_zero _).symm
  simp only [w,hL,hT,Full.wedge,TensorProduct.neg_tmul,TensorProduct.tmul_neg,
    TensorProduct.tmul_smul,← TensorProduct.smul_tmul',neg_smul,smul_sub,smul_neg]

variable [Infinite F]

theorem fullCut_poly_step (m : ℕ) (x : F) (hx : x ≠ 0) :
    Full.descend (W F) (fullCompatible F) ((formal F).poly (m+3) x) =
      -w F (Full.log x) ((formal F).poly (m+2) x) := by
  let L := (1:F) :: (List.replicate (m+1) 0 ++ [x])
  change Full.descend (W F) (fullCompatible F)
    (-cor (W F) (1 :: (List.replicate (m+2) 0 ++ [x]))) =
    -w F (Full.log x) (-cor (W F) L)
  rw [map_neg,Full.descend_cor]
  have he := Full.cut_step (W F) (Arel_le_W F) m (Units.mk0 x hx)
  change Full.cut (W F) (1 :: (List.replicate (m+2) 0 ++ [x])) =
    Full.wedge (cor (W F) L,0) (0,Full.log x) at he
  have en : ((-cor (W F) L,0) : Full.V (W F)) = -(cor (W F) L,0) :=
    Prod.ext rfl neg_zero.symm
  simp only [he,w,en,Full.wedge,TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  abel

private theorem inversion_step (m : ℕ) (x : F) (hx : x ≠ 0)
    (ih : (formal F).poly (m+2) x⁻¹ = (-1:ℚ)^(m+1) • (formal F).poly (m+2) x) :
    Full.descend (W F) (fullCompatible F) ((formal F).poly (m+3) x⁻¹ -
      (-1:ℚ)^(m+2) • (formal F).poly (m+3) x) = 0 := by
  have hl : Full.log x⁻¹ = -Full.log x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Full.log_mul (inv_ne_zero hx) hx,inv_mul_cancel₀ hx,Full.log_one]
  rw [map_sub,map_smul,fullCut_poly_step F m _ (inv_ne_zero hx),
    fullCut_poly_step F m _ hx,hl,ih,w_inverse,pow_succ (-1:ℚ) (m+1),mul_neg_one,smul_neg,
    sub_self]

local instance polyRatFuncInfinite : Infinite (RatFunc F) :=
  Infinite.of_injective (RatFunc.C : F →+* RatFunc F) (RatFunc.C : F →+* RatFunc F).injective

theorem formal_poly_inv (m : ℕ) (x : F) (hx : x ≠ 0) :
    (formal F).poly (m+2) x⁻¹ = (-1:ℚ)^(m+1) • (formal F).poly (m+2) x := by
  induction m generalizing F with
  | zero => simpa using formal_inv F x
  | succ m ih =>
    let z := dilogPath 0 x
    have hr0 : res (finiteResidue (0:F)) z = 0 := dilogPath_zero 0 x
    have hr1 : res (finiteResidue (1:F)) z = x := dilogPath_one 0 x
    have hn : z ≠ 0 := by
      intro he
      rw [he,res_zero] at hr1
      exact hx hr1.symm
    let y := (affine (RatFunc F)).poly (m+3) z⁻¹ -
      (-1:ℚ)^(m+2) • (affine (RatFunc F)).poly (m+3) z
    have hy : y ∈ (affine (RatFunc F)).weights (m+3) :=
      Submodule.sub_mem _ ((affine _).poly_mem_weights (m+3) _ (by omega))
        (Submodule.smul_mem _ _ ((affine _).poly_mem_weights (m+3) _ (by omega)))
    have hd : Full.descend (W (RatFunc F)) (fullCompatible (RatFunc F))
        (bar (RatFunc F) y) = 0 := by
      unfold y
      rw [map_sub,map_smul,bar_poly,bar_poly]
      exact inversion_step (RatFunc F) m z hn (ih (RatFunc F) z hn)
    have he := diff_of_full F (m+2) y hy hd
    simp only [y,map_sub,map_smul,atPoint_poly,bar_poly,finite_res_inv,hr0,hr1,inv_zero,
      formal_poly_at_zero,smul_zero,sub_zero] at he
    exact sub_eq_zero.mp he.symm

theorem formal_poly_inv_all (m : ℕ) (x : F) :
    (formal F).poly (m+2) x⁻¹ = (-1:ℚ)^(m+1) • (formal F).poly (m+2) x := by
  by_cases hx : x = 0
  · rw [hx,inv_zero,formal_poly_at_zero,smul_zero]
  exact formal_poly_inv F m x hx

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms fullCut_poly_step
#print axioms formal_poly_inv
#print axioms formal_poly_inv_all
