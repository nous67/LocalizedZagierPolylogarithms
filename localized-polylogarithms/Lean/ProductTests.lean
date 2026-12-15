import BlockSplit

/-!
# Product tests on the compact archimedean supports

There is a factor for every occurrence of a label. Labels may repeat
and the factors need only satisfy the estimates on their own supports.
The sup metric on the tuple costs one Lipschitz constant per factor.
-/

noncomputable section
open NumberField Finset WeightFive.FourierCount
open scoped Classical
namespace ProductTests
open GlobalSieve MainData

/-- Telescoping bounded complex factors, without dividing by any of them. -/
theorem difference {ι : Type*} (s : Finset ι) {f g : ι → ℂ}
    (hf : ∀ i, ‖f i‖ ≤ 1) (hg : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    let a := ∏ j ∈ s, f j
    let b := ∏ j ∈ s, g j
    have ha : ‖a‖ ≤ 1 := by
      rw [show a = _ from rfl, norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hf j)
    rw [show f i * a - g i * b = (f i - g i) * a + g i * (a-b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) ha)
      ((mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans ih)

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C] {k : ℕ}
  (P : Family (Axis F) C) (T : Finset C) (i : C) (j : Fin k → C)
  (hT : T.card ≤ k) (hi : i ∉ T) (hj : ∀ r, j r ∉ T)

section Factors

variable (ψ : Option (Fin k) → (Axis F → ℝ) → ℂ) {L : ℝ} (hL : 0 ≤ L)
  (hn : ∀ r, ∀ v ∈ P.Z (BlockIntegral.label i j r), ‖ψ r v‖ ≤ 1)
  (hl : ∀ r, ∀ v ∈ P.Z (BlockIntegral.label i j r),
    ∀ z ∈ P.Z (BlockIntegral.label i j r), ‖ψ r v - ψ r z‖ ≤ L * dist v z)

/-- Allow any ambient Lipschitz budget above the sum of the individual
bounds. This lets the three blocks use the same prescribed budget. -/
def testAt {Ltest : ℝ} (hcost : ((k:ℝ)+1)*L ≤ Ltest) : Test F P k T Ltest where
  i := i
  j := j
  Z y := ∏ r, ψ r (y r)
  count := hT
  head := hi
  tail := hj
  norm y hy := by
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun r _ => hn _ _ (hy r))
  lip y hy z hz := by
    refine (difference univ (fun r => hn _ _ (hy r)) (fun r => hn _ _ (hz r))).trans ?_
    calc
      _ ≤ ∑ _r : Option (Fin k), L * dist y z := sum_le_sum fun r _ =>
        (hl r _ (hy r) _ (hz r)).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist y z r) hL)
      _ = ((k:ℝ)+1)*L * dist y z := by
        rw [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcost dist_nonneg

theorem productAt {Ltest : ℝ} (hcost : ((k:ℝ)+1)*L ≤ Ltest) :
    BlockSplit.Product (testAt P T i j hT hi hj ψ hL hn hl hcost) :=
  ⟨ψ,hn,fun _ _ => rfl⟩

def test : Test F P k T (((k:ℝ)+1)*L) :=
  testAt P T i j hT hi hj ψ hL hn hl le_rfl

theorem test_Z (y : Option (Fin k) → Axis F → ℝ) :
    (test P T i j hT hi hj ψ hL hn hl).Z y = ∏ r, ψ r (y r) := rfl

theorem product : BlockSplit.Product (test P T i j hT hi hj ψ hL hn hl) :=
  productAt P T i j hT hi hj ψ hL hn hl le_rfl

end Factors

/-- Constant test with exactly zero Lipschitz budget. -/
def one : Test F P k T 0 :=
  testAt P T i j hT hi hj (fun _ _ => 1) (L := 0) le_rfl
    (by simp) (by simp) (by simp)

theorem one_Z (y : Option (Fin k) → Axis F → ℝ) : (one P T i j hT hi hj).Z y = 1 := by
  simp [one,testAt]

theorem one_product : BlockSplit.Product (one P T i j hT hi hj) :=
  ⟨fun _ _ => 1,by simp,fun y _ => by rw [one_Z]; simp⟩

end ProductTests
#print axioms ProductTests.difference
#print axioms ProductTests.productAt
#print axioms ProductTests.test_Z
#print axioms ProductTests.product
#print axioms ProductTests.one_Z
#print axioms ProductTests.one_product
