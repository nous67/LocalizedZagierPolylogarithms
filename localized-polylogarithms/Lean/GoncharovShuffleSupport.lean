import GoncharovCutShuffle
import GoncharovCutDynkinUpper

/-!
# Weight support of the shuffle pairing

A nonzero pairing identifies the degrees position by position. Signed
bracket expansion preserves length and total degree, and each interleaving
has the same total degree, even when labels coincide.
-/
noncomputable section
namespace GoncharovCut

variable {I A β : Type*} (wt : I → ℕ) (deg : β → I)

theorem shuffles_mass (p q r : List β) (hr : r ∈ shuffles p q) :
    (r.map (wt ∘ deg)).sum = (p.map (wt ∘ deg)).sum + (q.map (wt ∘ deg)).sum := by
  induction p, q using shuffles.induct generalizing r with
  | case1 q => simp [shuffles] at hr; simp [hr]
  | case2 a p => simp [shuffles] at hr; simp [hr]
  | case3 a p b q ih₁ ih₂ =>
    rw [shuffles,List.mem_append] at hr
    rcases hr with h|h
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      simp only [List.map_cons,List.sum_cons,ih₁ s hs,add_assoc]
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
      rw [List.map_cons,List.sum_cons,ih₂ s hs]
      simp only [List.map_cons,List.sum_cons]
      omega

variable (φ : (I × A) → β → ℚ)
    (hφ : ∀ i a b, φ (i,a) b ≠ 0 → i = deg b)

include hφ in
theorem pairing_degrees (w : List (I × A)) (r : List β) (h : pairing φ w r ≠ 0) :
    w.map Prod.fst = r.map deg := by
  induction w generalizing r with
  | nil => cases r <;> simp_all [pairing]
  | cons x w ih =>
    rcases r with _ | ⟨b,r⟩
    · exact False.elim (h rfl)
    rw [pairing] at h
    rw [List.map_cons,List.map_cons,hφ x.1 x.2 b (left_ne_zero_of_mul h),
      ih r (right_ne_zero_of_mul h)]

include hφ in
theorem Tree.pairing_support (t : Tree I A) (r : List β)
    (h : t.expand (fun w => pairing φ w r) ≠ 0) :
    t.size = r.length ∧ t.mass wt = (r.map (wt ∘ deg)).sum := by
  by_contra hn
  apply h
  rw [← t.expand_zero (V:=ℚ)]
  apply t.expand_congr_weight wt
  intro w hw hm
  by_contra hne
  have he := pairing_degrees deg φ hφ w r hne
  apply hn
  constructor
  · simpa only [List.length_map,hw] using congrArg List.length he
  · rw [← hm]
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun xs : List I => (xs.map wt).sum) he

theorem Tree.pairing_value (t : Tree I A) (r : List β) (h : t.size = r.length) :
    t.expand (fun w => pairing φ w r) = t.value (sequence φ r) 0 := by
  rw [← t.expand_value]
  refine t.expand_congr _ _ fun w hw => ?_
  exact (wordValue_pairing φ w [] r (hw.trans h)).symm

end GoncharovCut

#print axioms GoncharovCut.shuffles_mass
#print axioms GoncharovCut.Tree.pairing_support
#print axioms GoncharovCut.Tree.pairing_value
