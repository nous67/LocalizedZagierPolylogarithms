import SupportDifferenceBall

/-!
# Removing the reserve compensation after extension off the equation

Here the hypothesis is joint vanishing in a neighborhood of (x,0),
where the second coordinate is the tuple of small steps. The second
transfer raises each exponent by a factor d+1. No uniform neighborhood
over all basepoints of the open ball is required.
-/
noncomputable section
open Finset SlicePools DirectLabels Metric Filter
open scoped Topology
namespace SupportDifference
set_option maxHeartbeats 2100000

variable {C I V : Type} [Fintype C] [DecidableEq C] [DecidableEq I]
    {r : ℕ} {G : Groups C r} {e : I ↪ C} {T : Finset I} [NormedAddCommGroup V]
    (p : Plan G e T) (d : ℕ)

theorem pure_reserve_pair (b : I → V) (n : ℕ) :
    List.Forall₂ (fun u v : I → V => ∀ j ∈ T, (u-v) j = 0)
      (pureMoves T b n) (reserveMoves p b n) := by
  unfold pureMoves reserveMoves
  apply pair_flatMap
  intro i _
  apply pair_replicate
  intro j hj
  have hres := (p.inside (e i) _ (mem_insert_self _ _)).2
  have hr : j ≠ p.reserve (e i) := fun h => hres (h ▸ hj)
  by_cases hji : j = i
  · subst j
    simp [difference,hr]
  · simp [difference,hr,hji]

variable [Fintype I]

theorem pure_reserve_norm (b : I → V) (n : ℕ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hb : ∀ i ∈ T, ‖b i‖ ≤ ρ) :
    ∀ u ∈ pureMoves T b n ++ reserveMoves p b n, ‖u‖ ≤ ρ := by
  intro u hu
  rcases List.mem_append.mp hu with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_pure b h
    apply (pi_norm_le_iff_of_nonneg hρ).mpr
    intro j
    by_cases hji : j = i
    · subst j
      rw [Pi.single_eq_same]
      exact hb i hi
    · rw [Pi.single_eq_of_ne hji,norm_zero]
      exact hρ
  exact permitted_norm p b hρ hb (permit_reserve p b h)

theorem remove_reserve_ball (f : (I → V) → ℝ) (hf : External T d f)
    (b : I → V) (n : ℕ) {ρ R : ℝ} {x c : I → V}
    (hρ : 0 ≤ ρ) (hb : ∀ i ∈ T, ‖b i‖ ≤ ρ)
    (h : ∀ z ∈ ball c R, product (reserveMoves p b n) f z = 0)
    (hx : dist x c + ↑(d * (T.card*n)) * ρ < R) :
    product (pureMoves T b (n*(d+1))) f x = 0 := by
  rw [← pure_power_mul]
  exact SupportLeading.transfer_ball (fun v : I → V => ∀ j ∈ T, v j = 0)
    _ _ (pure_reserve_pair p b n) d f hf hρ (pure_reserve_norm p b n hρ hb) h
    (by rwa [pure_length])

theorem remove_reserve_at (f : (I → V) → ℝ) (hf : External T d f)
    (n : ℕ) {x : I → V}
    (h : ∀ᶠ q : (I → V) × (I → V) in 𝓝 (x,0),
      product (reserveMoves p q.2 n) f q.1 = 0) :
    ∀ᶠ q : (I → V) × (I → V) in 𝓝 (x,0),
      product (pureMoves T q.2 (n*(d+1))) f q.1 = 0 := by
  obtain ⟨ε,hε,hz⟩ := Metric.eventually_nhds_iff.mp h
  have hhalf : ε/2 < ε := by linarith
  obtain ⟨ρ,hρ,hbound⟩ := margin (d * (T.card*n)) hhalf
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min (ε/2) ρ,by positivity,?_⟩
  intro q hq
  rw [Prod.dist_eq,max_lt_iff] at hq
  have hy : dist q.1 x < ε/2 := (lt_min_iff.mp hq.1).1
  have hb : dist q.2 0 < ε/2 := (lt_min_iff.mp hq.2).1
  have hn : ‖q.2‖ < ρ := by
    rw [← dist_zero_right]
    exact (lt_min_iff.mp hq.2).2
  apply remove_reserve_ball p d f hf q.2 n hρ.le
    (fun i _ => (norm_le_pi_norm q.2 i).trans hn.le) (c := x) (R := ε)
  · intro z hzx
    apply hz (y := (z,q.2))
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨hzx,hb.trans hhalf⟩
  exact (add_lt_add_right hy _).trans hbound

theorem pure_local_at (f : (I → V) → ℝ) (hf : External T d f) {x : I → V}
    (h : ∀ᶠ q : (I → V) × (I → V) in 𝓝 (x,0),
      product (reserveMoves p q.2 (order T d)) f q.1 = 0) :
    ∀ᶠ q : (I → V) × (I → V) in 𝓝 (x,0),
      product (pureMoves T q.2 (order T d * (d+1))) f q.1 = 0 :=
  remove_reserve_at p d f hf _ h

theorem pure_local (f : (I → V) → ℝ) (hf : External T d f) {R : ℝ} (_hr : 0 < R)
    (h : ∀ x ∈ ball (0 : I → V) R, ∀ᶠ q : (I → V) × (I → V) in 𝓝 (x,0),
      product (reserveMoves p q.2 (order T d)) f q.1 = 0) :
    ∃ M : ℕ, ∀ x ∈ ball (0 : I → V) R, ∀ᶠ q : (I → V) × (I → V) in 𝓝 (x,0),
      product (pureMoves T q.2 (M+1)) f q.1 = 0 := by
  have hpos : 0 < order T d * (d+1) := by unfold order; positivity
  refine ⟨order T d * (d+1) - 1,?_⟩
  rw [Nat.sub_add_cancel hpos]
  exact fun x hx => pure_local_at p d f hf (h x hx)

end SupportDifference
#print axioms SupportDifference.pure_reserve_pair
#print axioms SupportDifference.remove_reserve_ball
#print axioms SupportDifference.remove_reserve_at
#print axioms SupportDifference.pure_local_at
#print axioms SupportDifference.pure_local
