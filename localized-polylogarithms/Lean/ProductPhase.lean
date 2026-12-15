import DisplacedPhase
import MainData

/-!
# Displaced tests on the full product of compact supports

The initial test may couple every coordinate. We control the variation
of the product of mixed embeddings by changing one coordinate at a time
and use the norm of the integral basis chart to pass to the metric on
the full tuple. The coefficient can already include all frozen factors.
-/

noncomputable section
open NumberField Finset Filter Real Module.Free
open NumberField.mixedEmbedding (mixedSpace)
open scoped Classical

namespace ProductPhase
open DisplacedPhase GlobalSieve MainData
set_option maxHeartbeats 900000

variable {F : Type} [Field F] [NumberField F] {ι C : Type*}

theorem product_lip (s : Finset ι) {x y : ι → mixedSpace F} {U D : ℝ}
    (hU : 1 ≤ U) (hD : 0 ≤ D) (hx : ∀ i, ‖x i‖ ≤ U)
    (hy : ∀ i, ‖y i‖ ≤ U) (hxy : ∀ i, ‖x i - y i‖ ≤ D) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ (s.card : ℝ) * U ^ s.card * D := by
  have hu := zero_le_one.trans hU
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    let a := ∏ j ∈ s, x j
    let b := ∏ j ∈ s, y j
    have hsplit : x i * a - y i * b = (x i-y i)*a + y i*(a-b) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have ha : ‖a‖ ≤ U ^ s.card := mixed_prod s (fun j _ => hx j)
    refine (add_le_add ((mixed_mul _ _).trans (mul_le_mul (hxy i) ha (norm_nonneg _) hD))
      ((mixed_mul _ _).trans (mul_le_mul (hy i) ih (norm_nonneg _) hu))).trans ?_
    calc
      _ ≤ D*(U^s.card * U) + U*((s.card:ℝ)*U^s.card*D) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (pow_nonneg hu _) hU) hD) le_rfl
      _ = _ := by rw [pow_succ]; ring

variable [Fintype ι]
  {y z : ι → ChooseBasisIndex ℤ (𝓞 F) → ℝ}

/-- The coefficient of the frequency is fixed as the scale varies. -/
def cost (F : Type) [Field F] [NumberField F] (n : ℕ) (R r : ℝ) : ℝ :=
  2*π * R * n * (max 1 (TileApprox.width F * r)) ^ n * TileApprox.width F

theorem phase_dist {R r L : ℝ} {A : mixedSpace F} {β : mixedSpace F →L[ℝ] ℝ}
    (hA : ‖A‖ ≤ R) (hβ : ‖β‖ ≤ L) (hy : ∀ i, ‖y i‖ ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) :
    ‖phase β (A * ∏ i, TileApprox.chart F (y i)) -
      phase β (A * ∏ i, TileApprox.chart F (z i))‖ ≤
      cost F (Fintype.card ι) R r * L * dist y z := by
  let U := max 1 (TileApprox.width F * r)
  have hw : 0 ≤ TileApprox.width F := norm_nonneg _
  have hR := (norm_nonneg _).trans hA
  have hL := (norm_nonneg _).trans hβ
  have hb (p : ChooseBasisIndex ℤ (𝓞 F) → ℝ) (hp : ‖p‖ ≤ r) :
      ‖TileApprox.chart F p‖ ≤ U :=
    ((TileApprox.chart F).toContinuousLinearMap.le_opNorm p).trans
      ((mul_le_mul_of_nonneg_left hp hw).trans (le_max_right _ _))
  have hd (i : ι) :
      ‖TileApprox.chart F (y i) - TileApprox.chart F (z i)‖ ≤ TileApprox.width F * dist y z := by
    rw [← map_sub]
    refine ((TileApprox.chart F).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ hw)
    rw [← dist_eq_norm]
    exact dist_le_pi_dist _ _ i
  have hp := product_lip univ (le_max_left 1 (TileApprox.width F * r))
    (mul_nonneg hw dist_nonneg) (fun i => hb _ (hy i)) (fun i => hb _ (hz i)) hd
  rw [card_univ] at hp
  refine (phase_lip β _ _).trans ?_
  rw [← mul_sub]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 2*π))
    ((mixed_mul A _).trans (mul_le_mul hA hp (norm_nonneg _) hR))
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold cost
  ring

private theorem combine {a b u v : ℂ} (hb : ‖b‖ ≤ 1) (hu : ‖u‖ = 1) :
    ‖a*u-b*v‖ ≤ ‖a-b‖ + ‖u-v‖ := by
  rw [show a*u-b*v = (a-b)*u+b*(u-v) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hu, mul_one, norm_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hb)

variable [Fintype C]

/-- A single threshold handles all the test functions and labels, including
repetitions, and all coefficients in a fixed ball. -/
theorem eventual (F : Type) [Field F] [NumberField F]
    (P : Family (ChooseBasisIndex ℤ (𝓞 F)) C) (k : ℕ) (R b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ {T : Finset C} (x : Test F P k T (exp (b*t)))
      (A : mixedSpace F) (β : mixedSpace F →L[ℝ] ℝ), ‖A‖ ≤ R → ‖β‖ ≤ exp (b*t) →
      ∃ z : Test F P k T (exp ((b+1)*t)), z.i = x.i ∧ z.j = x.j ∧
        ∀ y, z.Z y = x.Z y * phase β (A * ∏ r, TileApprox.chart F (y r)) := by
  let D := cost F (Fintype.card (Option (Fin k))) R P.R
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop D)]
    with t ht T x A β hA hβ
  let Z := fun y => x.Z y * phase β (A * ∏ r, TileApprox.chart F (y r))
  refine ⟨⟨x.i,x.j,Z,x.count,x.head,x.tail,?_,?_⟩,rfl,rfl,fun _ => rfl⟩
  · intro y hy
    rw [show Z y = _ from rfl, norm_mul, norm_phase, mul_one]
    exact x.norm y hy
  · intro y hy z hz
    have hd := phase_dist (y := y) (z := z) hA hβ
      (fun i => P.bound _ _ (hy i)) (fun i => P.bound _ _ (hz i))
    refine (combine (x.norm z hz) (norm_phase β _)).trans
      ((add_le_add (x.lip y hy z hz) hd).trans ?_)
    have hc : 1 + D ≤ exp t := by
      rw [add_comm]
      exact (add_le_add ht le_rfl).trans (add_one_le_exp _)
    calc
      _ = (1+D) * exp (b*t) * dist y z := by unfold D; ring
      _ ≤ exp t * exp (b*t) * dist y z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (exp_pos _).le) dist_nonneg
      _ = _ := by rw [← Real.exp_add, add_mul b, one_mul, add_comm (t:ℝ)]

end ProductPhase
#print axioms ProductPhase.product_lip
#print axioms ProductPhase.phase_dist
#print axioms ProductPhase.eventual
