import SupportGeometry

/-!
# Balancing prescribed labels at nonzero logarithmic totals

With at most N frozen labels, each block contains at least 3N+2 free
labels. For N at least two, distributing a residual of norm strictly
less than N+2 keeps each free label in the open half cube.
-/
noncomputable section
open DirectLabels SliceTop SupportGeometry Finset Filter
open scoped Classical Topology
namespace GoncharovCenter
set_option maxHeartbeats 2100000
variable {C E : Type} [Fintype C] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (G : Groups C (4*N+2)) (T : Finset C)

omit [Fintype C] in
theorem balance (hN : 2 ≤ N) (hT : T.card ≤ N) (A : Finset C) (hA : A.card = 4*N+2)
    (u : C → E) (hu : ∀ i ∈ T, ‖u i‖ ≤ 1) (z : E) (hz : ‖z‖ < 2) :
    ∃ y : E, ‖y‖ < 1/2 ∧
      ∀ v : C → E, (∀ i ∈ T, v i = u i) → (∀ i ∈ A \ T, v i = y) →
        ∑ i ∈ A, v i = z := by
  have h₀ := card_le_card (show A ∩ T ⊆ T from inter_subset_right)
  have h₁ := card_inter_add_card_sdiff A T
  have h₂ : (2:ℝ) * (2 + (A ∩ T).card) ≤ (A \ T).card := by
    exact_mod_cast (show 2 * (2 + (A ∩ T).card) ≤ (A \ T).card by omega)
  have hp : (0:ℝ) < (A \ T).card := by exact_mod_cast (show 0 < (A \ T).card by omega)
  let m := ∑ i ∈ A ∩ T, u i
  have hm : ‖m‖ ≤ (A ∩ T).card := by
    calc
      _ ≤ ∑ i ∈ A ∩ T, ‖u i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ A ∩ T, (1:ℝ) := sum_le_sum fun i hi => hu i (mem_inter.mp hi).2
      _ = _ := by simp
  let y := ((A \ T).card : ℝ)⁻¹ • (z - m)
  refine ⟨y,?_,?_⟩
  · rw [show y = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_lt_iff₀ hp]
    linarith [norm_sub_le z m]
  intro v hv hfree
  rw [← sum_inter_add_sum_diff A T v,
    sum_congr rfl (fun i hi => hv i (mem_inter.mp hi).2),
    sum_congr (s₁ := A \ T) rfl hfree,sum_const,← Nat.cast_smul_eq_nsmul ℝ]
  change m + ((A \ T).card : ℝ) • y = z
  rw [show y = _ from rfl,smul_inv_smul₀ hp.ne',add_sub_cancel]

theorem center (hN : 2 ≤ N) (hT : T.card ≤ N) (x : C → E) (hx : ∀ i ∈ T, ‖x i‖ ≤ 1)
    (target : Face → E) (ht : ‖target‖ < 2) :
    ∃ c : C → E, (∀ i ∈ T, c i = x i) ∧ (∀ i ∉ T, ‖c i‖ < 1/2) ∧ H G c = target := by
  have h (j) : ‖target j‖ < 2 := (norm_le_pi_norm target j).trans_lt ht
  obtain ⟨a,ha,h₁⟩ := balance T hN hT G.a G.ca x hx _ (h .a)
  obtain ⟨b,hb,h₂⟩ := balance T hN hT G.b G.cb x hx _ (h .b)
  obtain ⟨c,hc,h₃⟩ := balance T hN hT G.c G.cc x hx _ (h .c)
  let v := fun i => if i ∈ T then x i else if i ∈ G.a then a else if i ∈ G.b then b else c
  have hv : ∀ i ∈ T, v i = x i := fun i hi => if_pos hi
  refine ⟨v,hv,?_,?_⟩
  · intro i hi
    unfold v
    rw [if_neg hi]
    split_ifs <;> assumption
  funext j
  cases j
  · apply h₁ v hv
    intro i hi
    simp [v,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  · apply h₂ v hv
    intro i hi
    have hh := (mem_sdiff.mp hi).1
    simp [v,hh,(mem_sdiff.mp hi).2,disjoint_left.mp G.ab.symm hh]
  · apply h₃ v hv
    intro i hi
    have hh := (mem_sdiff.mp hi).1
    simp [v,(mem_sdiff.mp hi).2,disjoint_left.mp G.ac.symm hh,disjoint_left.mp G.bc.symm hh]

end GoncharovCenter
#print axioms GoncharovCenter.balance
#print axioms GoncharovCenter.center
