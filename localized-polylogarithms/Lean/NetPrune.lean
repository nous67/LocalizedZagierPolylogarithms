import RectangleNet
import ScreenPrune

/-!
# A single deletion using nets for the original probability laws

The net for each label is built before removal. The union of all nets
is tested against the character families. A surviving weighted point
then certifies the estimate at every rectangle for every label.
-/
noncomputable section
open scoped Classical
open Finset ScreenPrune
namespace NetPrune
variable {Y J Q P L : Type*} [Fintype Y] [Fintype J] [Fintype Q] [Fintype L]
    {H : Q → Type*}

theorem cut (p : L → Y → ℝ) (z : Y → J → ℝ) (F : Y → Finset P)
    (ψ : ∀ q, H q → Y → ℂ) (D : Q → Finset P)
    {δ B b : ℝ} {K : ℕ}
    (hp : ∀ i y, 0 ≤ p i y) (hn : ∀ i, ∑ y, p i y = 1)
    (hδ : 0 < δ) (hhalf : δ ≤ 1/2)
    (hB : ∀ i, ∀ a : Y → ℝ, (∀ y, 0 ≤ a y) → (∀ y, a y ≤ p i y) →
      ((flags a ψ δ).card : ℝ) ≤ B)
    (hK : ∀ q, (D q).card ≤ K) (hb : 0 ≤ b)
    (hpack : ∀ i r, ∑ y with r ∈ F y, p i y ≤ b)
    (hcost : ((Fintype.card L : ℝ) * (((⌊1/δ⌋₊ : ℝ)+1)^(2*Fintype.card J))) *
      (B * K) * b ≤ δ)
    (hχ : ∀ q h y, ‖ψ q h y‖ ≤ 1) :
    ∃ T : Finset Y,
      (∀ i, 1 - ∑ y ∈ T, p i y ≤ δ) ∧
      ∀ i, ∀ y ∈ T, p i y ≠ 0 → ∀ q, (∃ r ∈ D q, r ∈ F y) → ∀ h : H q,
      ∀ j, ∀ R : J → Set ℝ, (∀ l, (R l).OrdConnected) →
      ‖∑ x ∈ RectangleNet.box z R,
        ((WeightFive.UniformPruning.conditioned (p j) T x : ℝ) : ℂ) * ψ q h x‖ ≤
        2*δ + 2*(Fintype.card J:ℝ)*δ + δ := by

  choose grid _ hgrid using fun i => RectangleNet.net (p i) z (hp i) (hn i).le hδ
  let U := L × RectangleNet.Code J δ
  let a : U → Y → ℝ := fun u y => if y ∈ grid u.1 u.2 then p u.1 y else 0
  have ha (u : U) : ((flags (a u) ψ δ).card : ℝ) ≤ B := by
    apply hB u.1
    · intro y
      unfold a
      split
      · exact hp _ _
      · exact le_rfl
    · intro y
      unfold a
      split
      · exact le_rfl
      · exact hp _ _
  have hc : (Fintype.card U : ℝ) * (B * K) * b ≤ δ := by
    simp only [U,Fintype.card_prod,RectangleNet.card_code,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_add,Nat.cast_one]
    exact hcost
  let E := blacklist a ψ D δ
  let T := survivorsOf F E
  have hl (i : L) : 1 - ∑ y ∈ T, p i y ≤ δ :=
    ((screen p F a ψ D hp hn ha hK hb hpack hc hhalf).1 i).1
  refine ⟨T,hl,?_⟩
  intro i y hy hpy q hq h j R hR
  have hprune : prune p F E i y ≠ 0 := by
    have ht : 0 < ∑ x ∈ T, p i x := by linarith only [hl i,hhalf]
    change WeightFive.UniformPruning.conditioned (p i) T y ≠ 0
    rw [WeightFive.UniformPruning.conditioned, if_pos hy]
    exact div_ne_zero hpy ht.ne'
  obtain ⟨t,S,hs,hμ⟩ := hgrid j R hR
  exact ScreenPrune.rectangles p F a ψ D hp hn ha hK hb hpack hc hhalf hχ
    hprune hq h j (RectangleNet.box z R) ⟨(j,t),grid j t,S,rfl,hs,hμ⟩

end NetPrune
#print axioms NetPrune.cut
