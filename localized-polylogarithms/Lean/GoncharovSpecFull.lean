import GoncharovSpecCut
import GoncharovFullCut
import GoncharovRatSpecLog

/-! # Specialization of the cyclic sum including weight-one terms -/
noncomputable section
open CyclicSum Finset
open scoped Classical TensorProduct
namespace GoncharovCut.Presentation.Spec
open Full
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {K k X V : Type*} [Field K] [Field k]
  {O : ValuationSubring K} (r : O →+* k)
  [AddCommGroup V] [Module ℚ V]

theorem full_part (p : Module.Dual ℚ (V ⊗[ℚ] V)) (T : Full.V (Arel K) →ₗ[ℚ] V)
    (φ : X → K) (L : List X) :
    p (TensorProduct.map T T (Full.cut (Arel K) (L.map φ))) =
      part L (fun a b => alt p (T (fullCor (Arel K) (a.map φ))) (T (fullCor (Arel K) (b.map φ)))) := by
  rw [Full.cut_eq,List.length_map,map_sum,map_sum,part_range]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum,map_sum]
  refine sum_subset (s₂ := range L.length) ?_ ?_ |>.trans ?_
  · intro a ha
    rw [mem_Icc] at ha
    rw [mem_range]
    omega
  · intro a ha hn
    rw [mem_Icc] at hn
    rw [mem_range] at ha
    by_cases h : a < 1
    · have hl : (first (L.map φ) j a).length ≤ 1 := by
        simp only [first,List.length_take,List.length_rotate,List.length_map]
        omega
      simp [Full.wedge,fullCor_short _ le_rfl _ hl]
    · have hl : (second (L.map φ) j a).length ≤ 1 := by
        simp only [second,List.length_append,List.length_take,List.length_drop,
          List.length_rotate,List.length_map]
        omega
      simp [Full.wedge,fullCor_short _ le_rfl _ hl]
  · refine sum_congr rfl fun a _ => ?_
    rw [Full.wedge,first_map,second_map,map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul]
    rfl


variable (ℓ : G K →ₗ[ℚ] G k) (hℓ : ∀ x : K, res r x ≠ 0 → ℓ (log x) = log (res r x))

def fullSp : Full.V (Arel K) →ₗ[ℚ] Full.V (Arel k) := (sp r).prodMap ℓ

include hℓ in
theorem full_integral (M : List O) (h : ¬ Flat M r) :
    fullSp r ℓ (fullCor (Arel K) (M.map fun x : O => (x:K))) = fullCor (Arel k) (M.map r) := by
  refine Prod.ext (sp_integral r M h) ?_
  change ℓ (line (M.map fun x : O => (x:K))) = line (M.map r)
  by_cases hm : M.length = 2
  · match M with
    | [x,y] =>
      have hn : r y ≠ r x := by
        intro he
        apply h
        intro u hu v hv
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
        rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp_all
      have he : res r ((y:K)-x) = r y - r x := by
        rw [res,dif_pos (show (y:K)-x ∈ O from (y-x : O).property)]
        exact map_sub r y x
      change ℓ (log ((y:K)-x)) = log (r y - r x)
      rw [hℓ _ (by rw [he]; exact sub_ne_zero.mpr hn),he]
    | [] | [_] | _::_::_::_ => simp at hm
  · rw [line_ne _ (by rwa [List.length_map]),line_ne _ (by rwa [List.length_map]),map_zero]

include hℓ in
theorem full_cut_integral (M : List O) (h : ¬ Flat M r) :
    TensorProduct.map (fullSp r ℓ) (fullSp r ℓ) (Full.cut (Arel K) (M.map fun x : O => (x:K))) =
      Full.cut (Arel k) (M.map r) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro p
  rw [map_sub,sub_eq_zero,full_part]
  let T : Full.V (Arel k) →ₗ[ℚ] Full.V (Arel k) := LinearMap.id
  have he := full_part p T r M
  rw [show TensorProduct.map T T = LinearMap.id from TensorProduct.map_id,LinearMap.id_apply] at he
  rw [he]
  refine cancel p M r (fun a => fullSp r ℓ (fullCor (Arel K) (a.map fun x : O => (x:K))))
    (fun a => T (fullCor (Arel k) (a.map r))) ?_ ?_ ?_ ?_ ?_ h
  · intro x
    dsimp only
    rw [List.map_cons,List.map_nil,List.map_cons,List.map_nil,fullCor_short _ le_rfl _ (by simp),
      fullCor_short _ le_rfl _ (by simp),map_zero,map_zero]
  · exact full_integral r ℓ hℓ
  · intro A j
    dsimp only
    rw [List.map_rotate,fullCor_rotate _ le_rfl]
  · intro A j
    dsimp only
    rw [List.map_rotate,fullCor_rotate _ le_rfl]
  · intro x y b hx
    dsimp only
    rw [List.map_cons,List.map_cons,hx]


end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.full_integral
#print axioms GoncharovCut.Presentation.Spec.full_cut_integral
