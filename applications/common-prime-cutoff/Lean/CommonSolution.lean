import CommonProducts

/-! Convert an injective restriction on solutions of the paper's
three-product equation into seeds in the valuation coordinates. -/
open ArithmeticLocalization
open scoped Classical
noncomputable section
namespace CommonPrimeCutoff.Padding
set_option maxHeartbeats 1300000
variable {ι : Type} {X B n : ℕ}

variable {J : Type} [Fintype J] {p : ι → ℕ} {P : Finset ι} {H : ℕ} {η : ℝ}

def samples (p : ι → ℕ) (w : ℚ → J → ℝ) (X H : ℕ) (η : ℝ) :=
  data p (fun x : Points X H η => x.val) (fun x => w x.val)

namespace Products
variable (G : Products p P X)

/-- Equation (5) of Proposition 3.1 on a grid for one triple. -/
def Restricts (n : ℕ) (η : ℝ) (w : ℚ → J → ℝ) (a : Fin 3 → ℕ) : Prop :=
  ∀ f : Option J → (G.I → G.B) → ℝ, (∀ j, Low n (f j)) →
    (∀ m, G.Solution a η m → f none m + ∑ j, w (G.arg a m) j * f (some j) m = 0) →
    ∀ j m, f j m = 0

theorem point (hpX : ∀ i, p i ≤ X) {a : Fin 3 → ℕ} (ha : Admissible p P X B n a)
    (hH : ∀ m, B^(n+1) * scale X n * G.prod m 2 ≤ H)
    (m : G.I → G.B) (hm : G.Solution a η m) :
    ∃ x : Points X H η, x.val = G.arg a m ∧ 1 - x.val = (G.term a m 1:ℚ) / G.term a m 2 := by
  have hs (j : Fin 3) : Smooth X (G.term a m j) :=
    (ha.smooth hpX j).mul (G.prod_smooth m j)
  exact ratio_point (hs 0) (hs 1) (hs 2) hm.1 hm.2
    ((Nat.mul_le_mul_right _ (ha.bound 2).2).trans (hH m))

theorem seed (hp : ∀ i, (p i).Prime) (hpX : ∀ i, p i ≤ X)
    {a : Fin 3 → ℕ} (ha : Admissible p P X B n a)
    (hH : ∀ m, B^(n+1) * scale X n * G.prod m 2 ≤ H)
    {w : ℚ → J → ℝ} (hr : G.Restricts n η w a) :
    shift p (G.prod G.m₀) + shift p a ∈ seeds (samples p w X H η) n := by
  let E := {m : G.I → G.B // G.Solution a η m}
  choose x hx hx' using fun e : E => G.point hpX ha hH e.val e.property
  let L : Grid (samples p w X H η) n := {
    I := G.I
    B := G.B
    E := E
    pos := Subtype.val
    sample := x
    weight := G.weight a
    agree := fun e => G.agree hp a ha.pos e.val (x e).val (hx e) (hx' e)
    additive := G.low_weight hp a
    restrict := by
      intro f hf h
      apply hr f hf
      intro m hm
      let e : E := ⟨m,hm⟩
      have h' := congrFun (h e) ()
      change f none m + ∑ j, w (x e).val j * f (some j) m = 0 at h'
      rw [hx e] at h'
      exact h' }
  exact ⟨L,G.m₀,rfl⟩

end Products

/-- The remaining input at a fixed cutoff, formulated before any
valuation calculation. H is the intended height cap. The displayed
bound follows from the upper bound on the third block product. -/
def CommonGrid (p : ι → ℕ) (w : ℚ → J → ℝ) (X B n H : ℕ) (η : ℝ) : Prop :=
  ∀ P : Finset ι, P.card ≤ n+3 → ∃ G : Products p P X,
    (∀ m, B^(n+1) * scale X n * G.prod m 2 ≤ H) ∧
    ∀ a, Admissible p P X B n a → G.Restricts n η w a

theorem CommonGrid.bounded {w : ℚ → J → ℝ} (hg : CommonGrid p w X B n H η)
    (hp : ∀ i, (p i).Prime) (hpX : ∀ i, p i ≤ X) :
    BoundedGrids (samples p w X H η) p X B n := by
  intro P hP
  obtain ⟨G,hH,hr⟩ := hg P hP
  refine ⟨shift p (G.prod G.m₀),fun i hi => ?_,fun a ha => G.seed hp hpX ha hH (hr a ha)⟩
  exact sub_eq_zero.mpr ((G.avoids hp G.m₀ i hi 0).trans (G.avoids hp G.m₀ i hi 2).symm)

end CommonPrimeCutoff.Padding
#print axioms CommonPrimeCutoff.Padding.Products.point
#print axioms CommonPrimeCutoff.Padding.Products.seed
#print axioms CommonPrimeCutoff.Padding.CommonGrid.bounded
