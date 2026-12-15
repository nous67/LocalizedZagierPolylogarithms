import DirectBox
import DirectLabels

/-!
# Simultaneous prescribed coordinates and prescribed log totals

With 4N+2 labels in each group and at most N labels frozen, all
three log totals can be specified anywhere in the unit cube. Each
free label can be chosen in the half cube. The choice with three
zero totals is an interior solution of the midpoint equation in the
free coordinates, even for boundary values of frozen labels.
-/
noncomputable section
open NumberField WeightFive.FourierCount Metric Finset DirectLabels
open NumberField.mixedEmbedding (mixedSpace)
open scoped Classical
namespace DirectBox
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000
variable (F : Type) [Field F] [NumberField F]

theorem exp_add (x y : Coord F) :
    TileApprox.chart F (localChart F (x+y)) =
      TileApprox.chart F (localChart F x) * TileApprox.chart F (localChart F y) := by
  rw [chart_box,chart_box,chart_box]
  refine Prod.ext (funext fun i => Real.exp_add _ _) (funext fun i => ?_)
  change Complex.exp (Complex.equivRealProdCLM.symm (x.2 i + y.2 i)) = _
  rw [map_add,Complex.exp_add]
  rfl

variable {C : Type} {N : ℕ} (T : Finset C)

theorem exp_sum (u : C → Coord F) :
    TileApprox.chart F (localChart F (∑ i ∈ T, u i)) =
      ∏ i ∈ T, TileApprox.chart F (localChart F (u i)) := by
  induction T using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty,chart_zero]
  | @insert i T hi ih => rw [sum_insert hi,prod_insert hi,exp_add,ih]

theorem balance (h : T.card ≤ N) (A : Finset C) (hA : A.card = 4*N+2)
    (u : C → Coord F) (hu : ∀ i ∈ T, u i ∈ cube F) (z : Coord F) (hz : z ∈ cube F) :
    ∃ y : Coord F, ‖y‖ ≤ 1/2 ∧
      ∀ v : C → Coord F, (∀ i ∈ T, v i = u i) → (∀ i ∈ A \ T, v i = y) →
        ∑ i ∈ A, v i = z := by
  have h₀ := card_le_card (show A ∩ T ⊆ T from inter_subset_right)
  have h₁ := card_inter_add_card_sdiff A T
  have h₂ : (2:ℝ) * (1 + (A ∩ T).card) ≤ (A \ T).card := by
    exact_mod_cast (show 2 * (1 + (A ∩ T).card) ≤ (A \ T).card by omega)
  have hp : (0:ℝ) < (A \ T).card := by exact_mod_cast (show 0 < (A \ T).card by omega)
  let m := ∑ i ∈ A ∩ T, u i
  have hm : ‖m‖ ≤ (A ∩ T).card := by
    calc
      _ ≤ ∑ i ∈ A ∩ T, ‖u i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ A ∩ T, (1:ℝ) := sum_le_sum fun i hi =>
        by simpa only [cube,mem_closedBall,dist_zero_right] using hu i (mem_inter.mp hi).2
      _ = _ := by simp
  let y := ((A \ T).card : ℝ)⁻¹ • (z - m)
  refine ⟨y,?_,?_⟩
  · have hn : ‖z‖ ≤ 1 := by simpa only [cube,mem_closedBall,dist_zero_right] using hz
    rw [show y = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_le_iff₀ hp]
    linarith [norm_sub_le z m]
  intro v hv hfree
  rw [← sum_inter_add_sum_diff A T v,
    sum_congr rfl (fun i hi => hv i (mem_inter.mp hi).2),
    sum_congr (s₁ := A \ T) rfl hfree,sum_const,← Nat.cast_smul_eq_nsmul ℝ]
  change m + ((A \ T).card : ℝ) • y = z
  rw [show y = _ from rfl,smul_inv_smul₀ hp.ne',add_sub_cancel]

variable [Fintype C] (G : Groups C (4*N + 2))

theorem totals (h : T.card ≤ N) (u : C → Coord F) (hu : ∀ i ∈ T, u i ∈ cube F)
    (a b c : Coord F) (ha : a ∈ cube F) (hb : b ∈ cube F) (hc : c ∈ cube F) :
    ∃ v : C → Coord F, (∀ i ∈ T, v i = u i) ∧ (∀ i ∉ T, ‖v i‖ ≤ 1/2) ∧
      ∑ i ∈ G.a, v i = a ∧ ∑ i ∈ G.b, v i = b ∧ ∑ i ∈ G.c, v i = c := by
  obtain ⟨x,hx,h₁⟩ := balance F T h G.a G.ca u hu a ha
  obtain ⟨y,hy,h₂⟩ := balance F T h G.b G.cb u hu b hb
  obtain ⟨z,hz,h₃⟩ := balance F T h G.c G.cc u hu c hc
  let v := fun i => if i ∈ T then u i else if i ∈ G.a then x else if i ∈ G.b then y else z
  have hv : ∀ i ∈ T, v i = u i := fun i hi => if_pos hi
  refine ⟨v,hv,?_,h₁ _ hv ?_,h₂ _ hv ?_,h₃ _ hv ?_⟩
  · intro i hi
    unfold v
    rw [if_neg hi]
    split_ifs <;> assumption
  · intro i hi
    simp [v,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]
  · intro i hi
    have hh := (mem_sdiff.mp hi).1
    simp [v,hh,(mem_sdiff.mp hi).2,disjoint_left.mp G.ab.symm hh]
  · intro i hi
    have hh := (mem_sdiff.mp hi).1
    simp [v,(mem_sdiff.mp hi).2,disjoint_left.mp G.ac.symm hh,disjoint_left.mp G.bc.symm hh]

theorem midpoint (h : T.card ≤ N) (x : C → Vec F) (hx : ∀ i ∈ T, x i ∈ box F) :
    ∃ y : C → Vec F, (∀ i ∈ T, y i = x i) ∧ (∀ i ∉ T, y i ∈ interior (box F)) ∧
      (∏ i ∈ G.a, TileApprox.chart F (y i)) = 1 ∧
      (∏ i ∈ G.b, TileApprox.chart F (y i)) = 1 ∧
      (∏ i ∈ G.c, TileApprox.chart F (y i)) = 1 := by
  have h₀ : (0:Coord F) ∈ cube F := mem_closedBall_self zero_le_one
  obtain ⟨v,hv,hf,ha,hb,hc⟩ := totals F T G h (fun i => logs F (x i))
    (fun i hi => logs_mem F (hx i hi)) _ _ _ h₀ h₀ h₀
  refine ⟨fun i => localChart F (v i),?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (congrArg (localChart F) (hv i hi)).trans (chart_logs F (hx i hi))
  · intro i hi
    refine inner F (Set.mem_image_of_mem _ ?_)
    rw [mem_ball,dist_zero_right]
    exact (hf i hi).trans_lt (by norm_num)
  · rw [← exp_sum,ha,chart_zero]
  · rw [← exp_sum,hb,chart_zero]
  · rw [← exp_sum,hc,chart_zero]

end DirectBox
#print axioms DirectBox.exp_sum
#print axioms DirectBox.totals
#print axioms DirectBox.midpoint
