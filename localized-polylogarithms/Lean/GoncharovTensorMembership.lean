import GoncharovTensorSpan

/-!
# Membership in the simultaneous tensor space, coordinate by coordinate

The ambient product includes unused entries. The active entries are
independent, since each generator is inserted into a single coordinate.
-/
noncomputable section
open NumberField DirectSymbol Finset
open scoped Classical TensorProduct
namespace GoncharovTensor
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 680
set_option maxRecDepth 3900

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

structure Components (v : Target F i) : Prop where
  bottom_mem (r : Deg i) (h : 2 ≤ r.val) :
    v.1 r ∈ Submodule.span ℝ (Set.range fun x : RealLog F × RealLog F =>
      bottom (r.val-2) x.1 x.2)
  bottom_zero (r : Deg i) (h : r.val < 2) : v.1 r = 0
  tail_mem (j : PeriodCriterion.Index F i) (r : Deg i)
      (hj : j ≠ base F i) (hw : weight F i j + r.val ≤ i+2) :
    v.2 j r ∈ Submodule.span ℝ (Set.range (pure r.val (V:=RealLog F)))
  tail_zero (j : PeriodCriterion.Index F i) (r : Deg i)
      (h : ¬(j ≠ base F i ∧ weight F i j + r.val ≤ i+2)) : v.2 j r = 0

theorem sum_insertions (v : Target F i) :
    (∑ r : Deg i, putBottom F i r (v.1 r)) +
      (∑ j : PeriodCriterion.Index F i, ∑ r : Deg i, putTail F i j r (v.2 j r)) = v := by
  apply Prod.ext
  · funext r
    simp only [Prod.fst_add,Prod.fst_sum,Pi.add_apply,Finset.sum_apply]
    rw [sum_eq_single_of_mem r (mem_univ _)]
    · simp [putBottom,putTail]
    · intro t _ ht
      simp [putBottom,Ne.symm ht]
  · funext j r
    simp only [Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply]
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · have h : ∑ t : Deg i, (putBottom F i t (v.1 t)).2 j r = 0 := by simp [putBottom]
      rw [h,zero_add,sum_eq_single_of_mem r (mem_univ _)]
      · simp [putTail]
      · intro t _ ht
        simp [putTail,Ne.symm ht]
    · intro k _ hk
      simp [putTail,Ne.symm hk]

theorem mem_space_of_components (v : Target F i) (hv : Components F i v) :
    v ∈ space F i := by
  rw [← sum_insertions F i v]
  apply Submodule.add_mem
  · refine (space F i).sum_mem fun r _ => ?_
    by_cases h : 2 ≤ r.val
    · have hs : Submodule.span ℝ (Set.range fun x : RealLog F × RealLog F =>
          bottom (r.val-2) x.1 x.2) ≤ (space F i).comap (putBottom F i r) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨⟨q,p⟩,rfl⟩
        exact Submodule.subset_span (s:=blocks F i) (Or.inl ⟨r,q,p,h,rfl⟩)
      exact hs (hv.bottom_mem r h)
    · rw [hv.bottom_zero r (lt_of_not_ge h),map_zero]
      exact Submodule.zero_mem _
  · refine (space F i).sum_mem fun j _ => (space F i).sum_mem fun r _ => ?_
    by_cases h : j ≠ base F i ∧ weight F i j + r.val ≤ i+2
    · have hs : Submodule.span ℝ (Set.range (pure r.val (V:=RealLog F))) ≤
          (space F i).comap (putTail F i j r) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨p,rfl⟩
        exact Submodule.subset_span (s:=blocks F i) (Or.inr ⟨j,r,p,h.1,h.2,rfl⟩)
      exact hs (hv.tail_mem j r h.1 h.2)
    · rw [hv.tail_zero j r h,map_zero]
      exact Submodule.zero_mem _

omit [NumberField F] in
theorem block_components (v : Target F i) (h : v ∈ blocks F i) : Components F i v := by
  rcases h with ⟨s,q,p,hs,rfl⟩|⟨k,s,p,hk,hs,rfl⟩
  · constructor
    · intro r _
      by_cases hr : r = s
      · subst s
        simp only [putBottom,LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.single_apply,
          Pi.single_eq_same]
        exact Submodule.subset_span ⟨(q,p),rfl⟩
      · simp [putBottom,hr]
    · intro r hr
      have hn : r ≠ s := by intro e; subst r; omega
      simp [putBottom,hn]
    · intro j r _ _
      simp [putBottom]
    · intro j r _
      simp [putBottom]
  · constructor
    · intro r _
      simp [putTail]
    · intro r _
      simp [putTail]
    · intro j r _ _
      by_cases hj : j = k
      · subst k
        by_cases hr : r = s
        · subst s
          simp only [putTail,LinearMap.comp_apply,LinearMap.inr_apply,LinearMap.single_apply,
            Pi.single_eq_same]
          exact Submodule.subset_span ⟨p,rfl⟩
        · simp [putTail,hr]
      · simp [putTail,hj]
    · intro j r h
      by_cases hj : j = k
      · subst k
        have hn : r ≠ s := by intro e; subst r; exact h ⟨hk,hs⟩
        simp [putTail,hn]
      · simp [putTail,hj]

omit [NumberField F] in
theorem components_of_mem_space (v : Target F i) (hv : v ∈ space F i) : Components F i v := by
  change v ∈ Submodule.span ℝ (blocks F i) at hv
  induction hv using Submodule.span_induction with
  | mem v h => exact block_components F i v h
  | zero => constructor <;> intros <;> simp
  | add x y _ _ hx hy =>
    constructor
    · exact fun r h => Submodule.add_mem _ (hx.bottom_mem r h) (hy.bottom_mem r h)
    · intro r h
      simp [hx.bottom_zero r h,hy.bottom_zero r h]
    · exact fun j r hj hw => Submodule.add_mem _ (hx.tail_mem j r hj hw) (hy.tail_mem j r hj hw)
    · intro j r h
      simp [hx.tail_zero j r h,hy.tail_zero j r h]
  | smul a x _ hx =>
    constructor
    · exact fun r h => Submodule.smul_mem _ a (hx.bottom_mem r h)
    · intro r h
      simp [hx.bottom_zero r h]
    · exact fun j r hj hw => Submodule.smul_mem _ a (hx.tail_mem j r hj hw)
    · intro j r h
      simp [hx.tail_zero j r h]

theorem mem_space_iff (v : Target F i) : v ∈ space F i ↔ Components F i v :=
  ⟨components_of_mem_space F i v,mem_space_of_components F i v⟩

theorem range_le_space_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] Target F i) :
    LinearMap.range A ≤ space F i ↔ ∀ x, Components F i (A x) := by
  constructor
  · exact fun h x => (mem_space_iff F i _).mp (h ⟨x,rfl⟩)
  · rintro h _ ⟨x,rfl⟩
    exact (mem_space_iff F i _).mpr (h x)

/-- For the realification of a rational map it suffices to check
the components only on the original rational vectors. -/
theorem range_le_space_tmul_iff {M : Type*} [AddCommGroup M] [Module ℚ M]
    (A : (ℝ ⊗[ℚ] M) →ₗ[ℝ] Target F i) :
    LinearMap.range A ≤ space F i ↔ ∀ x : M, Components F i (A ((1:ℝ) ⊗ₜ[ℚ] x)) := by
  rw [range_le_space_iff]
  refine ⟨fun h x => h _,fun h z => (mem_space_iff F i _).mp ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul a x =>
    have ha : a ⊗ₜ[ℚ] x = a • ((1:ℝ) ⊗ₜ[ℚ] x) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [ha,map_smul]
    exact (space F i).smul_mem a ((mem_space_iff F i _).mpr (h x))

end GoncharovTensor
#print axioms GoncharovTensor.sum_insertions
#print axioms GoncharovTensor.mem_space_iff
#print axioms GoncharovTensor.range_le_space_iff
#print axioms GoncharovTensor.range_le_space_tmul_iff
