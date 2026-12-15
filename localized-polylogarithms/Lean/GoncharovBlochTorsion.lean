import GoncharovBWFinal

/-!
# Torsion in the integral exterior square

Base change of the integral wedge gives a pairing on rational vectors.
Clearing a denominator on the diagonal shows it is alternating. The map
out of the rational exterior square sends a rationalized integral wedge
back to its tensor with one. This detects torsion without a freeness
assumption on the multiplicative group.
-/
noncomputable section
open scoped TensorProduct Classical
open TensorProduct ZagierLocalization
open TensorProduct.AlgebraTensorModule (distribBaseChange)
open GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBloch
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 390000
set_option synthInstance.maxSize 800
set_option maxRecDepth 3900

section
variable (M : Type) [AddCommGroup M]

private theorem swap_pair (u v : M) :
    exteriorPower.ιMulti ℤ 2 ![u,v] = -exteriorPower.ιMulti ℤ 2 ![v,u] := by
  have h := (exteriorPower.ιMulti ℤ 2 (M:=M)).map_swap ![v,u] (show (0 : Fin 2) ≠ 1 by decide)
  have e : ![v,u] ∘ Equiv.swap 0 1 = ![u,v] := by funext i; fin_cases i <;> simp
  rw [e] at h
  exact h

private def intWedge : M ⊗[ℤ] M →ₗ[ℤ] ⋀[ℤ]^2 M :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun u v : M => exteriorPower.ιMulti ℤ 2 ![u,v])
    (by intro u v w; dsimp only; rw [AlternatingMap.map_vecCons_add])
    (by intro c u v; dsimp only; rw [AlternatingMap.map_vecCons_smul])
    (by
      intro u v w
      dsimp only
      rw [swap_pair M u (v+w),swap_pair M u v,swap_pair M u w,
        AlternatingMap.map_vecCons_add,neg_add])
    (by
      intro c u v
      dsimp only
      rw [swap_pair M u (c • v),swap_pair M u v,AlternatingMap.map_vecCons_smul,smul_neg]))

private def pairing :
    (ℚ ⊗[ℤ] M) ⊗[ℚ] (ℚ ⊗[ℤ] M) →ₗ[ℚ] ℚ ⊗[ℤ] (⋀[ℤ]^2 M) :=
  ((intWedge M).baseChange ℚ).comp (distribBaseChange ℤ ℚ M M).symm.toLinearMap

private theorem pairing_pure (x y : M) :
    pairing M (((1:ℚ) ⊗ₜ[ℤ] x) ⊗ₜ[ℚ] ((1:ℚ) ⊗ₜ[ℤ] y)) =
      (1:ℚ) ⊗ₜ[ℤ] (exteriorPower.ιMulti ℤ 2 ![x,y]) := by
  have he : distribBaseChange ℤ ℚ M M ((1:ℚ) ⊗ₜ[ℤ] (x ⊗ₜ[ℤ] y)) =
      ((1:ℚ) ⊗ₜ[ℤ] x) ⊗ₜ[ℚ] ((1:ℚ) ⊗ₜ[ℤ] y) := rfl
  rw [pairing,LinearMap.comp_apply,LinearEquiv.coe_coe,← he,LinearEquiv.symm_apply_apply]
  rfl

private theorem pairing_self (x : ℚ ⊗[ℤ] M) : pairing M (x ⊗ₜ[ℚ] x) = 0 := by
  obtain ⟨n,a,hn,ha⟩ := ZagierLocalization.clear x
  apply (zsmul_zero hn _).mp
  apply (zsmul_zero hn _).mp
  rw [← map_zsmul,← map_zsmul,smul_tmul' n x x,← tmul_smul,ha,pairing_pure]
  have he : exteriorPower.ιMulti ℤ 2 ![a,a] = 0 :=
    (exteriorPower.ιMulti ℤ 2).map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)
  rw [he,tmul_zero]

private def alternating :
    (ℚ ⊗[ℤ] M) [⋀^Fin 2]→ₗ[ℚ] (ℚ ⊗[ℤ] (⋀[ℤ]^2 M)) where
  toFun v := pairing M (v 0 ⊗ₜ[ℚ] v 1)
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp [Function.update,add_tmul,tmul_add]
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp [Function.update,tmul_smul,← smul_tmul']
  map_eq_zero_of_eq' := by
    intro v i j h hij
    have he : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> first | contradiction | exact h | exact h.symm
    rw [he,pairing_self]

end

variable (F : Type) [Field F]

private theorem rationalized (w : ⋀[ℤ]^2 (Additive Fˣ)) :
    exteriorPower.alternatingMapLinearEquiv (alternating (Additive Fˣ))
      (rationalizeExterior F w) = (1:ℚ) ⊗ₜ[ℤ] w := by
  let M := Additive Fˣ
  let H := (exteriorPower.alternatingMapLinearEquiv (alternating M)).restrictScalars ℤ
  have he : H.comp (exteriorPower.alternatingMapLinearEquiv (rationalizePair F)) =
      TensorProduct.mk ℤ ℚ (⋀[ℤ]^2 M) 1 := by
    apply exteriorPower.linearMap_ext
    ext v
    rw [LinearMap.compAlternatingMap_apply,LinearMap.compAlternatingMap_apply,
      LinearMap.comp_apply,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change exteriorPower.alternatingMapLinearEquiv (alternating M)
      (exteriorPower.ιMulti ℚ 2 (fun j => (1:ℚ) ⊗ₜ[ℤ] v j)) =
      (1:ℚ) ⊗ₜ[ℤ] (exteriorPower.ιMulti ℤ 2 v)
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    have hv : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
    exact (pairing_pure M (v 0) (v 1)).trans (by rw [hv])
  exact LinearMap.congr_fun he w

theorem kill_torsion (w : ⋀[ℤ]^2 (Additive Fˣ)) (hw : rationalizeExterior F w = 0) :
    ∃ n : ℕ, 0 < n ∧ n • w = 0 := by
  have h := rationalized F w
  rw [hw,map_zero] at h
  obtain ⟨n,hn,he⟩ := (ZagierLocalization.torsion_iff w).mp h.symm
  refine ⟨n.toNat,by omega,?_⟩
  rw [← natCast_zsmul,Int.toNat_of_nonneg hn.le,he]

end GoncharovBloch
#print axioms GoncharovBloch.kill_torsion
