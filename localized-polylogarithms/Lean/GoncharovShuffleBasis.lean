import GoncharovCutShuffle

/-!
# Separation and shuffle products in the free space of words

Single-letter coordinate tests give coordinate tests on arbitrary words.
The free-space shuffle sum counts every interleaving, including repetitions.
-/

noncomputable section
open scoped Classical
namespace GoncharovCut

variable {α β : Type*} (φ : α → β → ℚ)

/-- Extend a test word linearly in the input word. -/
def pairMap (w : List α) : (List β →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (pairing φ w)

@[simp] theorem pairMap_single (w : List α) (r : List β) (c : ℚ) :
    pairMap φ w (Finsupp.single r c) = c * pairing φ w r :=
  Finsupp.linearCombination_single _ _ _

theorem pairMap_delta (w : List α) (r : List β)
    (hw : ∀ q, pairing φ w q = if r = q then 1 else 0)
    (z : List β →₀ ℚ) : pairMap φ w z = z r := by
  rw [pairMap, Finsupp.linearCombination_apply, Finsupp.sum_eq_single r]
  · simp [hw]
  · intro i _ hi
    rw [hw, if_neg (Ne.symm hi), smul_zero]
  · intro _
    rw [zero_smul]

@[simp] theorem pairMap_nil (z : List β →₀ ℚ) : pairMap φ [] z = z [] := by
  apply pairMap_delta
  intro q
  cases q <;> simp [pairing]

section
variable (hφ : ∀ b, ∃ a, ∀ c, φ a c = if b = c then 1 else 0)
include hφ

theorem exists_pairing_delta (r : List β) :
    ∃ w : List α, ∀ q, pairing φ w q = if r = q then 1 else 0 := by
  induction r with
  | nil => exact ⟨[], fun q => by cases q <;> simp [pairing]⟩
  | cons b r ih =>
    obtain ⟨a,ha⟩ := hφ b
    obtain ⟨w,hw⟩ := ih
    refine ⟨a::w, fun q => ?_⟩
    cases q with
    | nil => simp [pairing]
    | cons c q =>
      by_cases h : b = c
      · subst c
        simp [pairing, ha, hw]
      · simp [pairing, ha, h]

theorem zero_of_pairs (z : List β →₀ ℚ) (h : ∀ w, pairMap φ w z = 0) : z = 0 := by
  apply Finsupp.ext
  intro r
  obtain ⟨w,hw⟩ := exists_pairing_delta φ hφ r
  exact (pairMap_delta φ w r hw z).symm.trans (h w)

theorem zero_of_nonempty (z : List β →₀ ℚ) (hz : z [] = 0)
    (h : ∀ w, w ≠ [] → pairMap φ w z = 0) : z = 0 := by
  apply zero_of_pairs φ hφ z
  intro w
  by_cases hw : w = []
  · rw [hw, pairMap_nil, hz]
  · exact h w hw

end

/-- Free-space shuffle product of two words, with multiplicities. -/
def shuffle_sum (p q : List β) : List β →₀ ℚ :=
  ((shuffles p q).map fun r => Finsupp.single r (1 : ℚ)).sum

theorem pairMap_shuffle_sum (w : List α) (p q : List β) :
    pairMap φ w (shuffle_sum p q) = ((shuffles p q).map (pairing φ w)).sum := by
  rw [shuffle_sum, map_list_sum, List.map_map]
  simp [Function.comp_def]

theorem shuffle_sum_eq_zero_of_length (p q r : List β) (hr : r.length ≠ p.length + q.length) :
    shuffle_sum p q r = 0 := by
  have h : ∀ u ∈ shuffles p q, u ≠ r := by
    rintro u hu rfl
    exact hr (shuffles_length p q _ hu)
  unfold shuffle_sum
  generalize shuffles p q = L at h ⊢
  induction L with
  | nil => simp
  | cons u L ih =>
    have h₁ := h u List.mem_cons_self
    have h₂ := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply,
      Finsupp.single_apply, if_neg h₁, h₂, zero_add]

theorem shuffle_sum_nil (p q : List β) (h : p ≠ [] ∨ q ≠ []) :
    shuffle_sum p q [] = 0 := by
  apply shuffle_sum_eq_zero_of_length
  rcases h with hp | hq
  · have := List.length_pos_iff.mpr hp
    simp only [List.length_nil]
    omega
  · have := List.length_pos_iff.mpr hq
    simp only [List.length_nil]
    omega

end GoncharovCut

#print axioms GoncharovCut.zero_of_pairs
#print axioms GoncharovCut.zero_of_nonempty
#print axioms GoncharovCut.pairMap_shuffle_sum
#print axioms GoncharovCut.shuffle_sum_nil
