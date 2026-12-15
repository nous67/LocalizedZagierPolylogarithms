import GoncharovSpecCancel

/-!
# Specialization commutes with the truncated cyclic cut

The proof implements Lemma 5 of Charlton–Matveiakin–Radchenko–Rudenko
after quotienting out weight one. A single normalization is used for the
whole tuple. The discrepancies for its children cancel in pairs.
-/
noncomputable section
open CyclicSum Finset
open scoped Classical TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {K k X V : Type*} [Field K] [Field k]
  {O : ValuationSubring K} (r : O →+* k)
  [AddCommGroup V] [Module ℚ V]

theorem cut_part (p : Module.Dual ℚ (V ⊗[ℚ] V)) (T : Space (Arel K) →ₗ[ℚ] V)
    (φ : X → K) (L : List X) :
    p (TensorProduct.map T T ((affine K).d (cor (Arel K) (L.map φ)))) =
      part L (fun a b => alt p (T (cor (Arel K) (a.map φ))) (T (cor (Arel K) (b.map φ)))) := by
  rw [show (affine K).d (cor (Arel K) (L.map φ)) = cut (Arel K) (L.map φ) from
    descend_cor _ _ _,cut,List.length_map,map_sum,map_sum,part_range]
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
    by_cases h : a < 2
    · have hl : (first (L.map φ) j a).length ≤ 2 := by
        simp only [first,List.length_take,List.length_rotate,List.length_map]
        omega
      simp [term,low _ le_rfl _ hl]
    · have hl : (second (L.map φ) j a).length ≤ 2 := by
        simp only [second,List.length_append,List.length_take,List.length_drop,
          List.length_rotate,List.length_map]
        omega
      simp [term,low _ le_rfl _ hl]
  · refine sum_congr rfl fun a _ => ?_
    rw [term,first_map,second_map,map_sub,TensorProduct.map_tmul,TensorProduct.map_tmul]
    rfl

theorem norm_presentation (L : List K) (hl : ¬ Flat L id) :
    ∃ M : List O, ¬ Flat M r ∧ cor (Arel K) L = cor (Arel K) (M.map (fun z : O => (z:K))) := by
  obtain ⟨m,t,h⟩ := exists_normal r L
  let φ : K → O := fun x => if h : m*x+t ∈ O then ⟨m*x+t,h⟩ else 0
  have hp (x : K) (hx : x ∈ L) : (φ x : K) = m*x+t := by
    simp [φ,h.integral x hx]
  have hr (x : K) (hx : x ∈ L) : r (φ x) = res r (m*x+t) := by
    simp [φ,res,h.integral x hx]
  refine ⟨L.map φ,fun hh => hl (h.separates ?_),?_⟩
  · intro x hx y hy
    dsimp only
    rw [← hr x hx,← hr y hy]
    exact hh _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
  · rw [List.map_map,Function.comp_def,List.map_congr_left (g:=fun x => m*x+t) hp]
    exact (affine_invariant _ le_rfl (Units.mk0 m h.unit) t L).symm

theorem sp_integral (M : List O) (h : ¬ Flat M r) :
    sp r (cor (Arel K) (M.map fun x : O => (x:K))) = cor (Arel k) (M.map r) := by
  have he (x : O) : res r x = r x := by rw [res,dif_pos x.property]
  rw [sp_cor,word_integral,List.map_map]
  · simp only [Function.comp_def,he]
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact a.property
  · intro hh
    apply h
    intro x hx y hy
    rw [← he x,← he y]
    exact hh _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)

theorem sp_cut_integral (M : List O) (h : ¬ Flat M r) :
    TensorProduct.map (sp r) (sp r) ((affine K).d (cor (Arel K) (M.map fun x : O => (x:K)))) =
      (affine k).d (cor (Arel k) (M.map r)) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro p
  rw [map_sub,sub_eq_zero,cut_part]
  let T : Space (Arel k) →ₗ[ℚ] Space (Arel k) := LinearMap.id
  have he := cut_part p T r M
  rw [show TensorProduct.map T T = LinearMap.id from TensorProduct.map_id,LinearMap.id_apply] at he
  rw [he]
  refine cancel p M r (fun a => sp r (cor (Arel K) (a.map fun x : O => (x:K))))
    (fun a => T (cor (Arel k) (a.map r))) ?_ ?_ ?_ ?_ ?_ h
  · intro x
    dsimp only
    rw [List.map_cons,List.map_nil,List.map_cons,List.map_nil,low _ le_rfl _ (by simp),
      low _ le_rfl _ (by simp),map_zero,map_zero]
  · exact sp_integral r
  · intro A j
    dsimp only
    rw [List.map_rotate,cyclic _ (basic_le_Arel K)]
  · intro A j
    dsimp only
    rw [List.map_rotate,cyclic _ (basic_le_Arel k)]
  · intro x y b hx
    dsimp only
    rw [List.map_cons,List.map_cons,hx]

theorem cor_flat {L : List K} (hl : Flat L id) : cor (Arel K) L = 0 := by
  cases L with
  | nil => exact low _ le_rfl [] (by simp)
  | cons x L =>
    have h : (x::L).map (fun _ => x) = x::L := by
      calc
        _ = (x::L).map id := List.map_congr_left fun a ha => hl _ (by simp) _ ha
        _ = _ := List.map_id _
    exact h ▸ cor_const (x::L) x

theorem sp_cut :
    (TensorProduct.map (sp r) (sp r)).comp (affine K).d = (affine k).d.comp (sp r) := by
  apply quotient_ext
  intro L
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  by_cases h : Flat L id
  · rw [cor_flat h,map_zero,map_zero,map_zero,map_zero]
  obtain ⟨M,hn,he⟩ := norm_presentation r L h
  rw [he,sp_integral r M hn,sp_cut_integral r M hn]

theorem sp_primitive {x : Space (Arel K)} (h : (affine K).d x = 0) :
    (affine k).d (sp r x) = 0 := by
  have he := LinearMap.congr_fun (sp_cut r) x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,h,map_zero] at he
  exact he.symm

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.norm_presentation
#print axioms GoncharovCut.Presentation.Spec.sp_integral
#print axioms GoncharovCut.Presentation.Spec.sp_cut_integral
#print axioms GoncharovCut.Presentation.Spec.sp_cut
#print axioms GoncharovCut.Presentation.Spec.sp_primitive
