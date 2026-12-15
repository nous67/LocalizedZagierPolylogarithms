import GoncharovSpecFinal

/-!
# Extension of coefficients for affine correlators

The coefficient map need only be a field embedding. Surjectivity is
unnecessary, since flatness of a normalized word can be reflected by
injectivity. In particular this applies to embeddings into ℂ.
-/
noncomputable section
open scoped Classical TensorProduct
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 3000000

variable {K L k l : Type*} [Field K] [Field L] [Field k] [Field l]

theorem embedAffine_ker (e : K →+* L) :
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

def embedAffine (e : K →+* L) : Space (Arel K) →ₗ[ℚ] Space (Arel L) :=
  (Arel K).liftQ (Finsupp.linearCombination ℚ
    (fun w : List K => cor (Arel L) (w.map e))) (embedAffine_ker e)

@[simp] theorem embedAffine_cor (e : K →+* L) (w : List K) :
    embedAffine e (cor (Arel K) w) = cor (Arel L) (w.map e) := by
  rw [embedAffine,cor,Submodule.mkQ_apply,Submodule.liftQ_apply,symbol,
    Finsupp.linearCombination_single,one_smul]

theorem embedAffine_weights (e : K →+* L) (n : ℕ) :
    (affine K).weights n ≤ ((affine L).weights n).comap (embedAffine e) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,w,hw,rfl⟩
  change embedAffine e (cor (Arel K) (readList u w)) ∈ (affine L).weights n
  rw [embedAffine_cor]
  exact (affine L).cor_mem_weights (by simpa only [readList,List.length_map] using hw)

variable {O : ValuationSubring K} {P : ValuationSubring L}
    (r : O →+* k) (s : P →+* l) (e : K →+* L) (d : k →+* l)
    (hi : ∀ x ∈ O, e x ∈ P) (hr : ∀ x ∈ O, res s (e x) = d (res r x))

include hi hr in
theorem word_embedAffine (w : List K) : word s (w.map e) = embedAffine d (word r w) := by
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
  rw [word_normal s hn,word_normal r h,reduced,reduced,embedAffine_cor,List.map_map,List.map_map]
  exact congrArg (cor (Arel l)) (List.map_congr_left he)

include hi hr in
theorem sp_embedAffine (z : Space (Arel K)) : sp s (embedAffine e z) = embedAffine d (sp r z) := by
  have h : (sp s).comp (embedAffine e) = (embedAffine d).comp (sp r) := by
    apply quotient_ext
    intro w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,embedAffine_cor,sp_cor,sp_cor]
    exact word_embedAffine r s e d hi hr w
  exact LinearMap.congr_fun h z


end GoncharovCut.Presentation.Spec

namespace GoncharovCut.Presentation.Full
open Spec
set_option maxHeartbeats 2000000
variable {K k : Type*} [Field K] [Field k] (e : K →+* k)

def logEmbed : G K →ₗ[ℚ] G k := logMap e.toMonoidWithZeroHom

@[simp] theorem logEmbed_log (x : K) : logEmbed e (log x) = log (e x) := logMap_apply _ x

theorem logEmbed_line (L : List K) : logEmbed e (line L) = line (L.map e) := by
  match L with
  | [] | [_] | _::_::_::_ => simp [line]
  | [x,y] => simp [line]

abbrev fullEmbedAffine := (embedAffine e).prodMap (logEmbed e)

@[simp] theorem fullEmbedAffine_cor (L : List K) :
    fullEmbedAffine e (fullCor (Arel K) L) = fullCor (Arel k) (L.map e) :=
  Prod.ext (embedAffine_cor e L) (logEmbed_line e L)

theorem cut_embedAffine (L : List K) :
    cut (Arel k) (L.map e) = TensorProduct.map (fullEmbedAffine e) (fullEmbedAffine e) (cut (Arel K) L) := by
  simp only [cut_eq,List.length_map,map_sum,wedge,map_sub,TensorProduct.map_tmul,
    fullEmbedAffine_cor,first,second,List.map_take,List.map_drop,
    List.map_append,List.map_rotate]

theorem d_embedAffine (x : Space (Arel K)) :
    d k (embedAffine e x) = TensorProduct.map (fullEmbedAffine e) (fullEmbedAffine e) (d K x) := by
  have h : (d k).comp (embedAffine e) = (TensorProduct.map (fullEmbedAffine e) (fullEmbedAffine e)).comp (d K) := by
    apply quotient_ext
    intro L
    rw [LinearMap.comp_apply,embedAffine_cor,d_cor,LinearMap.comp_apply,d_cor,cut_embedAffine]
  exact LinearMap.congr_fun h x

theorem delta_embedAffine (x : V (Arel K)) :
    delta k (fullEmbedAffine e x) = TensorProduct.map (fullEmbedAffine e) (fullEmbedAffine e) (delta K x) :=
  d_embedAffine e x.1

end GoncharovCut.Presentation.Full

#print axioms GoncharovCut.Presentation.Spec.embedAffine_cor
#print axioms GoncharovCut.Presentation.Spec.embedAffine_weights
#print axioms GoncharovCut.Presentation.Spec.sp_embedAffine
#print axioms GoncharovCut.Presentation.Full.d_embedAffine
