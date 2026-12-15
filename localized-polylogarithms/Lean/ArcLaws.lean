import ArcCompare
import ArcFamily

/-!
# The same laws at every fixed weight and precision

For every fixed label count and number field the choice is made before
the lengths of the products and all the accuracy exponents. The
multiplicative mixing result is used only through its actual conclusions.
-/
noncomputable section
open NumberField Finset Filter Real Module.Free
open scoped Classical
namespace ArcLaws
open ArcTest ArcCompare TileScales FrozenLaws
variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : GlobalSieve.Family (ChooseBasisIndex ℤ (𝓞 F)) C)

structure System (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ) : Prop where
  sieve : Good F P S w
  screen : Screened F S w
  mix : ∀ (k : ℕ) (p b : ℝ), 0 ≤ p → 0 ≤ b → ∀ᶠ t : ℕ in atTop,
    Ready (S t) (w t) k (height t) (exp (b*t)) (exp ((t:ℝ)^2)) (exp (-p*t))

theorem laws [Nonempty C]
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) :
    ∃ (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ), System F P S w := by
  obtain ⟨S,w,hg,hs,hm⟩ := SimultaneousMix.laws F P h
  refine ⟨S,w,hg,hs,?_⟩
  intro k p b hp hb
  filter_upwards [hm k (2*p) b (by positivity) hb] with t ht
  have he : exp (-p*t)^2 = exp (-(2*p)*t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold Ready
  rw [he]
  exact ht

theorem decay {p K b : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ K) (hb : 0 ≤ b) :
    ∀ᶠ t : ℕ in atTop, let δ := exp (-(p+K+b+10)*t)
                       let X := exp (b*t)
                       δ^2 ≤ X ∧ exp (K*t)*(9*X*δ) ≤ exp (-p*t) := by
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 := Nat.cast_nonneg (α := ℝ) t
  dsimp only
  constructor
  · have hδ : exp (-(p+K+b+10)*t) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht0)
    exact (pow_le_one₀ (exp_pos _).le hδ).trans (one_le_exp_iff.mpr (by positivity))
  · have h9 : 9 ≤ exp (10*(t:ℝ)) := le_trans (by linarith) (add_one_le_exp _)
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 (exp_pos _).le)
        (exp_pos _).le) (exp_pos _).le) ?_
    simp only [← Real.exp_add]
    apply le_of_eq
    congr 1
    ring

end ArcLaws
#print axioms ArcLaws.laws
#print axioms ArcLaws.decay
