import GoncharovFullDescent
import GoncharovRatAffineAct
import GoncharovRatSpecLog

/-! # Field equivariance of the full affine cut -/
noncomputable section
open scoped TensorProduct
namespace GoncharovCut.Presentation.Full
open Spec
set_option maxHeartbeats 2000000
variable {K k : Type*} [Field K] [Field k] (e : K ≃+* k)

def logAct : G K →ₗ[ℚ] G k := logMap e.toRingHom.toMonoidWithZeroHom

@[simp] theorem logAct_log (x : K) : logAct e (log x) = log (e x) := logMap_apply _ x

theorem logAct_line (L : List K) : logAct e (line L) = line (L.map e) := by
  match L with
  | [] | [_] | _::_::_::_ => simp [line]
  | [x,y] => simp [line]

abbrev fullAct := (act e).prodMap (logAct e)

@[simp] theorem fullAct_cor (L : List K) :
    fullAct e (fullCor (Arel K) L) = fullCor (Arel k) (L.map e) :=
  Prod.ext (act_cor e L) (logAct_line e L)

theorem cut_act (L : List K) :
    cut (Arel k) (L.map e) = TensorProduct.map (fullAct e) (fullAct e) (cut (Arel K) L) := by
  simp only [cut_eq,List.length_map,map_sum,wedge,map_sub,TensorProduct.map_tmul,
    fullAct_cor,first,second,List.map_take,List.map_drop,
    List.map_append,List.map_rotate]

theorem d_act (x : Space (Arel K)) :
    d k (act e x) = TensorProduct.map (fullAct e) (fullAct e) (d K x) := by
  have h : (d k).comp (act e) = (TensorProduct.map (fullAct e) (fullAct e)).comp (d K) := by
    apply quotient_ext
    intro L
    rw [LinearMap.comp_apply,act_cor,d_cor,LinearMap.comp_apply,d_cor,cut_act]
  exact LinearMap.congr_fun h x

theorem delta_act (x : V (Arel K)) :
    delta k (fullAct e x) = TensorProduct.map (fullAct e) (fullAct e) (delta K x) :=
  d_act e x.1

end GoncharovCut.Presentation.Full
#print axioms GoncharovCut.Presentation.Full.d_act
#print axioms GoncharovCut.Presentation.Full.delta_act
