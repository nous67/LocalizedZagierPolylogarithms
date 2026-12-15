import SupportDifferenceReserve
import SupportLeadingBall
import SupportPolynomialExternal

/-!
# Local maximal-support isolation on a ball

All selected translations preserve the sums in the three blocks.
The size of every step is bounded by the largest chosen shift norm.
The margin is uniform in the basepoint and no smoothness is needed.
-/
noncomputable section
open Finset SlicePools DirectLabels Metric MvPolynomial
namespace SupportDifference
set_option maxHeartbeats 2400000

variable {J σ : Type*} {C I V : Type} [Fintype C] [Fintype I] [DecidableEq C] [DecidableEq I]
    {r : ℕ} {G : Groups C r} {e : I ↪ C} {T : Finset I} [NormedAddCommGroup V]
    (p : Plan G e T) (b : I → V) (d : ℕ)

theorem permitted_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (hb : ∀ i ∈ T, ‖b i‖ ≤ ρ)
    {u : I → V} (hu : Permitted p b u) : ‖u‖ ≤ ρ := by
  obtain ⟨i,hi,l,_,rfl⟩ := hu
  apply (pi_norm_le_iff_of_nonneg hρ).mpr
  intro j
  unfold difference
  split_ifs <;> simp [hb i hi,hρ]

theorem reserve_ball (s : Finset J) (U : J → Finset I) (f : J → (I → V) → ℝ)
    (hcard : ∀ j ∈ s, (U j).card ≤ T.card)
    (hdegree : ∀ j ∈ s, External (U j) d (f j))
    {ρ R : ℝ} {x c : I → V} (hρ : 0 ≤ ρ) (hb : ∀ i ∈ T, ‖b i‖ ≤ ρ)
    (hx : dist x c + ↑(T.card * order T d) * ρ < R)
    (h : ∀ y ∈ ball c R, (∀ a : C,
      (∑ j ∈ univ.filter (fun j => e j ∈ block G a), y j) =
        ∑ j ∈ univ.filter (fun j => e j ∈ block G a), x j) →
      ∑ j ∈ s, f j y = 0) :
    product (reserveMoves p b (order T d)) (∑ j ∈ s with U j = T, f j) x = 0 := by
  apply reserve_group p b d s U f hcard hdegree
  intro ts ht hu
  exact h _ (SupportLeading.translate_mem_ball hρ hx ts ht
    (fun u hv => permitted_norm p b hρ hb (hu u hv))) (shifted_total p b x ts hu)

/-- A single positive bound for every basepoint in the inner ball. -/
theorem margin (n : ℕ) {R R' : ℝ} (h : R' < R) :
    ∃ ρ : ℝ, 0 < ρ ∧ R' + n * ρ < R := by
  have hn : 0 < (n:ℝ) + 1 := by positivity
  let ρ := (R-R') / (n+1 : ℝ)
  have hρ : 0 < ρ := div_pos (sub_pos.mpr h) hn
  have he : ((n:ℝ)+1)*ρ = R-R' := mul_div_cancel₀ _ hn.ne'
  exact ⟨ρ,hρ,by linarith⟩

theorem reserve_polynomial (s : Finset J) (U : J → Finset I)
    (φ : J → (I → V) →+ (σ → ℝ)) (a : J → σ → ℝ)
    (P : J → MvPolynomial σ ℝ) (g : J → (I → V) → ℝ)
    (hcard : ∀ j ∈ s, (U j).card ≤ T.card)
    (hp : ∀ j ∈ s, (P j).totalDegree ≤ d)
    (hg : ∀ j ∈ s, ∀ x y, (∀ i ∈ U j, x i = y i) → g j x = g j y)
    {ρ R : ℝ} {x c : I → V} (hρ : 0 ≤ ρ) (hb : ∀ i ∈ T, ‖b i‖ ≤ ρ)
    (hx : dist x c + ↑(T.card * order T d) * ρ < R)
    (h : ∀ y ∈ ball c R, (∀ k : C,
      (∑ j ∈ univ.filter (fun j => e j ∈ block G k), y j) =
        ∑ j ∈ univ.filter (fun j => e j ∈ block G k), x j) →
      ∑ j ∈ s, g j y * eval (a j + φ j y) (P j) = 0) :
    product (reserveMoves p b (order T d))
      (fun z => ∑ j ∈ s with U j = T, g j z * eval (a j + φ j z) (P j)) x = 0 := by
  have he := reserve_ball p b d s U (fun j z => g j z * eval (a j + φ j z) (P j))
    hcard (fun j hj => external_polynomial _ _ _ _ _ _ (hp j hj) (hg j hj))
    hρ hb hx h
  have heq : (∑ j ∈ s with U j = T, fun z => g j z * eval (a j + φ j z) (P j)) =
      (fun z => ∑ j ∈ s with U j = T, g j z * eval (a j + φ j z) (P j)) := by
    funext z
    rw [Finset.sum_apply]
  rw [heq] at he
  exact he

end SupportDifference
#print axioms SupportDifference.permitted_norm
#print axioms SupportDifference.reserve_ball
#print axioms SupportDifference.margin
#print axioms SupportDifference.reserve_polynomial
