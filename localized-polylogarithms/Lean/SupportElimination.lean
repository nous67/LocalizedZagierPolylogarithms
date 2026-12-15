import SupportDifferenceBall
import SupportTensorExternal

/-!
# Isolation of a weighted coefficient vector

Freeze the weights at the point of evaluation. All the shifts used
in the isolation preserve the block sums and hence the weights.
-/
noncomputable section
open Finset Filter Metric DirectLabels SlicePools SupportTensor SupportDifference
open scoped Classical Topology
namespace SupportElimination
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 3900

variable {C I D J : Type} [Fintype C] [Fintype I] [Fintype D] [Fintype J]
  [DecidableEq C] [DecidableEq I] {m : ℕ} {G : Groups C m} {e : I ↪ C}
  {T : Finset I} (p : Plan G e T) (w : Space I D → J → ℝ) (ok : Space I D → Prop)
  {r : ℝ} (s : Finset (Finset I)) (f : Finset I → J → Space I D → ℝ)
  (hs : ∀ U ∈ s, U.card ≤ T.card) (ht : T ∈ s)
  (he : ∀ x ∈ ball 0 r, ok x → (∑ j, w x j * (∑ U ∈ s, f U j x)) = 0)

def Stable (G : Groups C m) (e : I ↪ C) (w : Space I D → J → ℝ) (ok : Space I D → Prop) :=
  ∀ x, ok x → ∀ y : Space I D, (∀ a : C,
      (∑ l ∈ univ.filter (fun l => e l ∈ block G a), y l) =
        ∑ l ∈ univ.filter (fun l => e l ∈ block G a), x l) → ok y ∧ w y = w x

def PolynomialFiber (T : Finset I) (w : Space I D → J → ℝ) (ok : Space I D → Prop) :=
  ∀ x : Space I D, ‖x‖ ≤ 1 → ∀ g : J → Space I D → ℝ,
    (∀ j, ∃ P : MvPolynomial (I × D) ℝ, ∀ y : Space I D,
      (∀ a ∈ T, y a = x a) → g j y = MvPolynomial.eval (Function.uncurry y) P) →
    (∀ y : Space I D, ‖y‖ ≤ max ‖x‖ (1/2) → ok y → (∑ j, w y j * g j y) = 0) →
    ∀ j, g j x = 0

omit [DecidableEq I] in
theorem uniform_degree (hp : ∀ U j, Piece U r (f U j)) :
    ∃ d : ℕ, ∀ U j, External U d (f U j) := by
  choose a ha using fun U j => (hp U j).external
  let b := fun U => univ.sup (a U)
  exact ⟨univ.sup b,fun U j => ha U j _ ((le_sup (f := a U) (mem_univ j)).trans
    (le_sup (f := b) (mem_univ U)))⟩

variable (d : ℕ) (hdeg : ∀ U j, External U d (f U j)) (hw : Stable G e w ok)

include hs ht he hw hdeg in
theorem weighted (x b : Space I D) (hx : ok x)
    (hb : ‖x‖ + ↑(T.card * order T d) * ‖b‖ < r) :
    (∑ j, w x j * product (reserveMoves p b (order T d)) (f T j) x) = 0 := by
  let a (U : Finset I) : Space I D → ℝ := ∑ j, w x j • f U j
  have hd (U) (_ : U ∈ s) : External (id U) d (a U) := by
    refine external_sum d _ _ (fun j _ => ?_)
    intro vs hv hu
    rw [map_smul,hdeg U j vs hv hu,smul_zero]
  have hz (y : Space I D) (hy : y ∈ ball 0 r)
      (hxy : ∀ a : C, (∑ l ∈ univ.filter (fun l => e l ∈ block G a), y l) =
        ∑ l ∈ univ.filter (fun l => e l ∈ block G a), x l) :
      ∑ U ∈ s, a U y = 0 := by
    obtain ⟨hy',heq⟩ := hw x hx y hxy
    have H := he y hy hy'
    rw [heq] at H
    simp only [a,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_comm]
    simpa only [Finset.mul_sum] using H
  have H := reserve_ball p b d s id a hs hd (x := x) (c := 0)
    (norm_nonneg b) (fun l _ => norm_le_pi_norm b l) (by rwa [dist_zero_right]) hz
  have eq : (∑ U ∈ s with id U = T, a U) = a T := by
    refine sum_eq_single_of_mem T ?_ ?_
    · exact mem_filter.mpr ⟨ht,rfl⟩
    exact fun U hu hne => False.elim (hne (mem_filter.mp hu).2)
  rw [eq] at H
  simpa only [a,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using H

end SupportElimination
#print axioms SupportElimination.uniform_degree
#print axioms SupportElimination.weighted
