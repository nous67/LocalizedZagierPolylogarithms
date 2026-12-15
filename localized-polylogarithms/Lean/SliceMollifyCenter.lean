import SliceShift

/-!
# Centers and free neighborhoods for prescribed label values

The zero-total extension is strictly inside the one-third cube off
the prescribed set. One reserve in each group then suffices to vary
the three totals independently while varying every other unprescribed
coordinate. The bounds are uniform in the prescribed values.
-/
noncomputable section
open Finset DirectLabels SliceShift
open scoped Classical
namespace SliceMollify
set_option maxHeartbeats 1800000
variable {C E : Type} [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (G : Groups C (4*N+2)) (T : Finset C)

omit [Fintype C] in
theorem adjust_small (hT : T.card ≤ N) {A : Finset C} (hA : A.card = 4*N+2)
    (z : ↥T → E) (hz : ‖z‖ ≤ 1) : ‖adjust ∅ T A z‖ < 1/3 := by
  have hp := (sizes ∅ T (by simpa using hT) hA).1
  have hi := card_le_card (show A ∩ T ⊆ T from inter_subset_right)
  have hs := card_sdiff_add_card_inter A T
  have hc : 3 * ((A ∩ T).card : ℝ) < (A \ T).card := by
    exact_mod_cast (show 3 * (A ∩ T).card < (A \ T).card by omega)
  rw [adjust,norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    inv_mul_lt_iff₀ hp,total,empty_union]
  calc
    _ ≤ ∑ i ∈ A ∩ T, ‖pad T z i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ A ∩ T, (1:ℝ) := sum_le_sum fun i _ => (pad_bound T z i).trans hz
    _ = ((A ∩ T).card : ℝ) := by simp
    _ < _ := by linarith

theorem center_third (hT : T.card ≤ N) (x : C → E) (hx : ∀ i ∈ T, ‖x i‖ ≤ 1) :
    ∃ y : C → E, (∀ i ∈ T, y i = x i) ∧ (∀ i ∉ T, ‖y i‖ < 1/3) ∧
      (∑ i ∈ G.a, y i) = 0 ∧ (∑ i ∈ G.b, y i) = 0 ∧ (∑ i ∈ G.c, y i) = 0 := by
  let z : ↥T → E := fun i => x i
  have hz : ‖z‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => hx i i.property
  have he := extend_mem G ∅ T (by simp) (by simpa using hT) z
  refine ⟨extend G ∅ T z,fun i hi => extend_at G ∅ T z ⟨i,hi⟩,?_,he.2⟩
  intro i hi
  simp only [extend, empty_union, if_neg hi]
  split_ifs
  · exact adjust_small T hT G.ca z hz
  · exact adjust_small T hT G.cb z hz
  · exact adjust_small T hT G.cc z hz

theorem center (hT : T.card ≤ N) (x : C → E) (hx : ∀ i ∈ T, ‖x i‖ ≤ 1) :
    ∃ y : C → E, (∀ i ∈ T, y i = x i) ∧ (∀ i ∉ T, ‖y i‖ < 1/2) ∧
      (∑ i ∈ G.a, y i) = 0 ∧ (∑ i ∈ G.b, y i) = 0 ∧ (∑ i ∈ G.c, y i) = 0 := by
  obtain ⟨y,he,hb,hs⟩ := center_third G T hT x hx
  exact ⟨y,he,fun i hi => (hb i hi).trans (by norm_num),hs⟩

theorem reserves (hT : T.card ≤ N) :
    (∃ a ∈ G.a, a ∉ T) ∧ (∃ b ∈ G.b, b ∉ T) ∧ (∃ c ∈ G.c, c ∉ T) :=
  ⟨exists_mem_notMem_of_card_lt_card (by rw [G.ca]; omega),
    exists_mem_notMem_of_card_lt_card (by rw [G.cb]; omega),
    exists_mem_notMem_of_card_lt_card (by rw [G.cc]; omega)⟩

/-- Any perturbation and any three targets of norm at most this value
are allowed, simultaneously. -/
def margin (N : ℕ) : ℝ := (1/6) / ((4*N+2 : ℕ) : ℝ)

theorem margin_pos (N : ℕ) : 0 < margin N := by unfold margin; positivity

theorem margin_scale (N : ℕ) : ((4*N+2 : ℕ) : ℝ) * margin N = 1/6 :=
  mul_div_cancel₀ _ (by positivity)

theorem margin_le (N : ℕ) : margin N ≤ 1/6 := by
  have h : (1 : ℝ) ≤ ((4*N+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 4*N+2 by omega)
  exact (le_mul_of_one_le_left (margin_pos N).le h).trans_eq (margin_scale N)

omit [Fintype C] [NormedSpace ℝ E] in
theorem reserve_bound {A : Finset C} (hA : A.card = 4*N+2) {i : C} (hi : i ∈ A)
    {v : C → E} (hv : ∀ j, ‖v j‖ ≤ margin N) {u : E} (hu : ‖u‖ ≤ margin N) :
    ‖u - ∑ j ∈ A.erase i, v j‖ ≤ 1/6 := by
  have hc : (A.erase i).card + 1 = 4*N+2 := by rw [card_erase_of_mem hi,hA]; omega
  calc
    _ ≤ ‖u‖ + ‖∑ j ∈ A.erase i, v j‖ := norm_sub_le _ _
    _ ≤ margin N + ∑ j ∈ A.erase i, ‖v j‖ := add_le_add hu (norm_sum_le _ _)
    _ ≤ margin N + ∑ _j ∈ A.erase i, margin N :=
      add_le_add le_rfl (sum_le_sum fun j _ => hv j)
    _ = ((4*N+2 : ℕ) : ℝ) * margin N := by
      rw [sum_const,nsmul_eq_mul,← hc,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    _ = 1/6 := margin_scale N

omit [Fintype C] [NormedSpace ℝ E] in
theorem reserve_sum {A : Finset C} {i : C} (hi : i ∈ A) {v w : C → E} {u : E}
    (hw : w i = u - ∑ j ∈ A.erase i, v j)
    (he : ∀ j ∈ A.erase i, w j = v j) : ∑ j ∈ A, w j = u := by
  rw [← sum_erase_add _ _ hi,hw,sum_congr rfl he,add_sub_cancel]

/-- Change a perturbation only at the three reserve slots, assigning each
group the indicated total. -/
def repair (a b c : C) (v : C → E) (u₁ u₂ u₃ : E) (i : C) :=
  if i = a then u₁ - ∑ j ∈ G.a.erase a, v j else
  if i = b then u₂ - ∑ j ∈ G.b.erase b, v j else
  if i = c then u₃ - ∑ j ∈ G.c.erase c, v j else v i

omit [NormedSpace ℝ E] in
theorem repair_sums {a b c : C} (ha : a ∈ G.a) (hb : b ∈ G.b) (hc : c ∈ G.c)
    (v : C → E) (u₁ u₂ u₃ : E) :
    let w := repair G a b c v u₁ u₂ u₃
    (∑ i ∈ G.a, w i) = u₁ ∧ (∑ i ∈ G.b, w i) = u₂ ∧ (∑ i ∈ G.c, w i) = u₃ := by
  intro w
  have h₁ (i : C) (hi : i ∈ G.a) : i ≠ b ∧ i ≠ c :=
    ⟨fun he => disjoint_left.mp G.ab hi (he.symm ▸ hb),
      fun he => disjoint_left.mp G.ac hi (he.symm ▸ hc)⟩
  have h₂ (i : C) (hi : i ∈ G.b) : i ≠ a ∧ i ≠ c :=
    ⟨fun he => disjoint_left.mp G.ab.symm hi (he.symm ▸ ha),
      fun he => disjoint_left.mp G.bc hi (he.symm ▸ hc)⟩
  have h₃ (i : C) (hi : i ∈ G.c) : i ≠ a ∧ i ≠ b :=
    ⟨fun he => disjoint_left.mp G.ac.symm hi (he.symm ▸ ha),
      fun he => disjoint_left.mp G.bc.symm hi (he.symm ▸ hb)⟩
  refine ⟨reserve_sum (v:=v) ha ?_ ?_,reserve_sum (v:=v) hb ?_ ?_,
    reserve_sum (v:=v) hc ?_ ?_⟩
  · simp [w,repair]
  · intro i hi
    obtain ⟨h,hi⟩ := mem_erase.mp hi
    simp [w,repair,h,(h₁ i hi).1,(h₁ i hi).2]
  · simp [w,repair,(h₂ b hb).1]
  · intro i hi
    obtain ⟨h,hi⟩ := mem_erase.mp hi
    simp [w,repair,h,(h₂ i hi).1,(h₂ i hi).2]
  · simp [w,repair,(h₃ c hc).1,(h₃ c hc).2]
  · intro i hi
    obtain ⟨h,hi⟩ := mem_erase.mp hi
    simp [w,repair,h,(h₃ i hi).1,(h₃ i hi).2]

omit [NormedSpace ℝ E] in
theorem repair_bound {a b c : C} (ha : a ∈ G.a) (hb : b ∈ G.b) (hc : c ∈ G.c)
    {v : C → E} (hv : ∀ i, ‖v i‖ ≤ margin N) {u₁ u₂ u₃ : E}
    (h₁ : ‖u₁‖ ≤ margin N) (h₂ : ‖u₂‖ ≤ margin N) (h₃ : ‖u₃‖ ≤ margin N)
    (i : C) : ‖repair G a b c v u₁ u₂ u₃ i‖ ≤ 1/6 := by
  unfold repair
  split_ifs
  · exact reserve_bound G.ca ha hv h₁
  · exact reserve_bound G.cb hb hv h₂
  · exact reserve_bound G.cc hc hv h₃
  · exact (hv i).trans (margin_le N)

theorem repair_smooth (a b c : C) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (C → E) × E × E × E =>
      repair G a b c p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine contDiff_pi.mpr fun i => ?_
  unfold repair
  split_ifs <;> fun_prop

/-- The center is chosen before the reserves. Apart from the prescribed
and reserve labels, every coordinate can vary independently in a closed
ball of radius margin N, as can each of the three target totals. -/
theorem center_neighborhood (hT : T.card ≤ N) (x : C → E) (hx : ∀ i ∈ T, ‖x i‖ ≤ 1) :
    ∃ y : C → E, (∀ i ∈ T, y i = x i) ∧ (∀ i ∉ T, ‖y i‖ < 1/3) ∧
      (∑ i ∈ G.a, y i) = 0 ∧ (∑ i ∈ G.b, y i) = 0 ∧ (∑ i ∈ G.c, y i) = 0 ∧
    ∀ a ∈ G.a, a ∉ T → ∀ b ∈ G.b, b ∉ T → ∀ c ∈ G.c, c ∉ T →
    ∀ v : C → E, (∀ i, ‖v i‖ ≤ margin N) →
    ∀ u₁ u₂ u₃ : E, ‖u₁‖ ≤ margin N → ‖u₂‖ ≤ margin N → ‖u₃‖ ≤ margin N →
    ∃ z : C → E, (∀ i ∈ T, z i = x i) ∧ (∀ i ∉ T, ‖z i‖ < 1/2) ∧
      (∀ i ∉ T, i ≠ a → i ≠ b → i ≠ c → z i = y i + v i) ∧
      (∑ i ∈ G.a, z i) = u₁ ∧ (∑ i ∈ G.b, z i) = u₂ ∧ (∑ i ∈ G.c, z i) = u₃ := by
  obtain ⟨y,he,hy,hya,hyb,hyc⟩ := center_third G T hT x hx
  refine ⟨y,he,hy,hya,hyb,hyc,?_⟩
  intro a ha ha' b hb hb' c hc hc' v hv u₁ u₂ u₃ h₁ h₂ h₃
  let f := fun i => if i ∈ T then 0 else v i
  have hfv : ∀ i, ‖f i‖ ≤ margin N := by
    intro i
    unfold f
    split
    · rw [norm_zero]; exact (margin_pos N).le
    · exact hv i
  let w := repair G a b c f u₁ u₂ u₃
  have hw : ∀ i, ‖w i‖ ≤ 1/6 := repair_bound G ha hb hc hfv h₁ h₂ h₃
  obtain ⟨hwa,hwb,hwc⟩ := repair_sums G ha hb hc f u₁ u₂ u₃
  refine ⟨fun i => y i + w i,?_,?_,?_,?_⟩
  · intro i hi
    have hxa : i ≠ a := fun h => ha' (h ▸ hi)
    have hxb : i ≠ b := fun h => hb' (h ▸ hi)
    have hxc : i ≠ c := fun h => hc' (h ▸ hi)
    simp [he i hi,w,repair,hxa,hxb,hxc,f,hi]
  · intro i hi
    exact (norm_add_le _ _).trans_lt (by linarith [hy i hi,hw i])
  · intro i hi hxa hxb hxc
    simp [w,repair,hxa,hxb,hxc,f,hi]
  · simp only [w,sum_add_distrib,hya,hyb,hyc,zero_add,hwa,hwb,hwc,and_self]

end SliceMollify
#print axioms SliceMollify.center
#print axioms SliceMollify.reserves
#print axioms SliceMollify.repair_smooth
#print axioms SliceMollify.center_neighborhood
