import NumberFieldSources

/-!
# Reading the grading from the images of all correlators

The number-field comparison maps each word to the corresponding
formal word. The image of a fixed weight is computed here instead
of assuming a separate grading comparison. The weight-one summand
is included in the proof of surjectivity.
-/
noncomputable section
open scoped Classical TensorProduct
open NumberField PeriodCriterion BBDR.Published
open GoncharovCut GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace NumberFieldAudit
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4100

variable (F : Type) [Field F] [NumberField F]
    {C : Type} [AddCommGroup C] [Module ℚ C]
    (c : List F → C) (r : C →ₗ[ℚ] Full.V (W F))
    (hr : ∀ L : List F, 2 ≤ L.length → r (c L) = Full.fullCor (W F) L)

def weight (n : ℕ) : Submodule ℚ C :=
  Submodule.span ℚ {x | ∃ L : List F, L.length = n+1 ∧ c L = x}

include hr in
theorem high_word {L : List F} (h : 3 ≤ L.length) :
    r (c L) = ((formal F).cor L,0) := by
  rw [hr L (by omega),Full.fullCor,Full.line_ne L (by omega)]
  rfl

include hr in
theorem map_weight (n : ℕ) (hn : 2 ≤ n) :
    (weight F c n).map r = ((formal F).weights n).prod (⊥ : Submodule ℚ (Full.G F)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,weight]
    apply Submodule.span_le.mpr
    rintro _ ⟨L,hL,rfl⟩
    change r (c L) ∈ ((formal F).weights n).prod (⊥ : Submodule ℚ (Full.G F))
    rw [high_word F c r hr (by omega : 3 ≤ L.length)]
    exact ⟨(formal F).cor_mem_weights hL,Submodule.zero_mem _⟩
  · let U := (weight F c n).map r
    let i := LinearMap.inl ℚ (Space (W F)) (Full.G F)
    have hi : (formal F).weights n ≤ U.comap i := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e,M,hM,rfl⟩
      have h : (readList e M).length = n+1 := by rw [readList,List.length_map,hM]
      exact ⟨c (readList e M),Submodule.subset_span ⟨_,h,rfl⟩,
        high_word F c r hr (by omega : 3 ≤ (readList e M).length)⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = 0 at hy
    subst y
    exact hi hx

include hr in
theorem higher_range (x : Space (W F)) : (x,(0 : Full.G F)) ∈ LinearMap.range r := by
  let i := LinearMap.inl ℚ (Space (W F)) (Full.G F)
  have h : (⨆ n, (formal F).weights n) ≤ (LinearMap.range r).comap i := by
    refine iSup_le fun n => ?_
    by_cases hn : 2 ≤ n
    · intro z hz
      have hm : (z,(0 : Full.G F)) ∈ (weight F c n).map r := by
        rw [map_weight F c r hr n hn]
        exact ⟨hz,Submodule.zero_mem _⟩
      obtain ⟨v,_,hv⟩ := hm
      exact ⟨v,hv⟩
    · have he : (formal F).weights n = ⊥ :=
        low_weights (W F) (Arel_le_W F) (compatible F) n (by omega)
      rw [he]
      exact bot_le
  rw [exhaustive F] at h
  exact h (Submodule.mem_top : x ∈ (⊤ : Submodule ℚ (Space (W F))))

omit [NumberField F] in
include hr in
theorem log_range (z : Full.G F) : ((0 : Space (W F)),z) ∈ LinearMap.range r := by
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb =>
    simpa only [Prod.mk_add_mk,zero_add] using (LinearMap.range r).add_mem ha hb
  | tmul q u =>
    let x := Additive.toMul u
    have hp : r (c [0,(x:F)]) = (0,(1:ℚ) ⊗ₜ[ℤ] u) := by
      rw [hr _ (by simp),Full.fullCor_pair _ (Arel_le_W F),sub_zero,Full.log_unit]
      rfl
    refine ⟨q • c [0,(x:F)],?_⟩
    rw [map_smul,hp,Prod.smul_mk,smul_zero,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

include hr in
theorem surjective : Function.Surjective r := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := higher_range F c r hr x
  obtain ⟨b,hb⟩ := log_range F c r hr y
  exact ⟨a+b,by rw [map_add,ha,hb,Prod.mk_add_mk,zero_add,add_zero]⟩

include hr in
theorem bijective (hinj : Function.Injective r) : Function.Bijective r :=
  ⟨hinj,surjective F c r hr⟩

end NumberFieldAudit
#print axioms NumberFieldAudit.high_word
#print axioms NumberFieldAudit.map_weight
#print axioms NumberFieldAudit.higher_range
#print axioms NumberFieldAudit.log_range
#print axioms NumberFieldAudit.surjective
#print axioms NumberFieldAudit.bijective
