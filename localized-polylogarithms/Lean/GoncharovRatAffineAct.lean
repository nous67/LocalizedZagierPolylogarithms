import GoncharovSpecMap

/-! # Change of field on affine correlators

Field isomorphisms act on the quotient by mapping every letter. If
integral elements and their residues are transported, specialization
commutes with this action even on words whose original letters have poles.
-/

noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 2100000

variable {K L k l : Type*} [Field K] [Field L] [Field k] [Field l]

theorem act_ker (e : K ≃+* L) :
    Arel K ≤ LinearMap.ker (Finsupp.linearCombination ℚ
      (fun w : List K => cor (Arel L) (w.map e))) := by
  let f := fun w : List K => cor (Arel L) (w.map e)
  have h (w : List K) : Finsupp.linearCombination ℚ f (symbol w) = cor (Arel L) (w.map e) := by
    rw [symbol,Finsupp.linearCombination_single,one_smul]
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · intro z hz
    change Finsupp.linearCombination ℚ f z = 0
    change Rel K z at hz
    cases hz with
    | cyclic w j => rw [map_sub,h,h,List.map_rotate,cyclic _ (basic_le_Arel L),sub_self]
    | scale c w hw =>
      rw [map_sub,h,h,sub_eq_zero]
      let d := Units.mk0 (e c) (map_ne_zero_iff e e.injective |>.mpr c.ne_zero)
      have hs := scale (Arel L) (basic_le_Arel L) d (w.map e) (by simpa using hw)
      simpa only [List.map_map,Function.comp_def,map_mul,d,Units.val_mk0] using hs
    | sparse a w hw => rw [h,sparse_map e a w hw]
  · intro z hz
    change Finsupp.linearCombination ℚ f z = 0
    change AffineRel K z at hz
    cases hz with
    | low w hw => rw [h,low _ le_rfl _ (by simpa using hw)]
    | shift t w =>
      rw [map_sub,h,h,sub_eq_zero]
      simpa only [List.map_map,Function.comp_def,map_add] using
        translate (Arel L) le_rfl (e t) (w.map e)

def act (e : K ≃+* L) : Space (Arel K) →ₗ[ℚ] Space (Arel L) :=
  (Arel K).liftQ (Finsupp.linearCombination ℚ
    (fun w : List K => cor (Arel L) (w.map e))) (act_ker e)

@[simp] theorem act_cor (e : K ≃+* L) (w : List K) :
    act e (cor (Arel K) w) = cor (Arel L) (w.map e) := by
  rw [act,cor,Submodule.mkQ_apply,Submodule.liftQ_apply,symbol,
    Finsupp.linearCombination_single,one_smul]

@[simp] theorem act_refl (z : Space (Arel K)) : act (RingEquiv.refl K) z = z := by
  have h : act (RingEquiv.refl K) = LinearMap.id := by
    apply quotient_ext
    intro w
    simp
  rw [h, LinearMap.id_apply]

@[simp] theorem act_symm (e : K ≃+* L) (z : Space (Arel K)) :
    act e.symm (act e z) = z := by
  have h : (act e.symm).comp (act e) = LinearMap.id := by
    apply quotient_ext
    intro w
    simp [Function.comp_def]
  exact LinearMap.congr_fun h z

def actEquiv (e : K ≃+* L) : Space (Arel K) ≃ₗ[ℚ] Space (Arel L) :=
  LinearEquiv.ofLinear (act e) (act e.symm)
    (LinearMap.ext (act_symm e.symm)) (LinearMap.ext (act_symm e))

theorem act_weights (e : K ≃+* L) (n : ℕ) :
    (affine K).weights n ≤ ((affine L).weights n).comap (act e) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,w,hw,rfl⟩
  change act e (cor (Arel K) (readList u w)) ∈ (affine L).weights n
  rw [act_cor]
  exact (affine L).cor_mem_weights (by simpa only [readList,List.length_map] using hw)

variable {O : ValuationSubring K} {P : ValuationSubring L}
    (r : O →+* k) (s : P →+* l) (e : K ≃+* L) (d : k ≃+* l)
    (hi : ∀ x ∈ O, e x ∈ P) (hr : ∀ x ∈ O, res s (e x) = d (res r x))

include hi hr in
theorem word_act (w : List K) : word s (w.map e) = act d (word r w) := by
  obtain ⟨m,t,h⟩ := exists_normal r w
  have he (x : K) (hx : x ∈ w) :
      res s (e m * e x + e t) = d (res r (m*x+t)) := by
    rw [← map_mul, ← map_add]
    exact hr _ (h.integral x hx)
  have hn : Normal s (w.map e) (e m) (e t) := by
    refine ⟨(map_ne_zero_iff e e.injective).mpr h.unit,?_,?_⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      rw [← map_mul, ← map_add]
      exact hi _ (h.integral _ hx)
    · intro hf
      have h' : Flat w (fun x => res r (m*x+t)) := by
        intro x hx y hy
        apply d.injective
        rw [← he x hx, ← he y hy]
        exact hf _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      exact congrArg e (h.separates h' _ hu _ hv)
  rw [word_normal s hn,word_normal r h,reduced,reduced,act_cor,List.map_map,List.map_map]
  exact congrArg (cor (Arel l)) (List.map_congr_left he)

include hi hr in
theorem sp_act (z : Space (Arel K)) : sp s (act e z) = act d (sp r z) := by
  have h : (sp s).comp (act e) = (act d).comp (sp r) := by
    apply quotient_ext
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,act_cor,sp_cor,sp_cor]
    exact word_act r s e d hi hr w
  exact LinearMap.congr_fun h z

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.act_cor
#print axioms GoncharovCut.Presentation.Spec.sp_act
