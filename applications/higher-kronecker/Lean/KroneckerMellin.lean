import KroneckerWindow
import KroneckerSeries

/-!
The ordinary formula for the binary lattice series of §2. No
functional equation, derivative identity or theta symmetry is assumed.
The remaining arithmetic input concerns the regulator ratios and
the identification of ideal classes with these lattices.
-/
open Filter NumberField Module PeriodCriterion ZagierIntegral BBDR.Published
open ArithmeticLocalization.Local
open scoped Classical
noncomputable section
namespace HigherKronecker
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable {H : Type} [Field H] [NumberField H] {i : ℕ} {η : ℝ}
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (ρ : ∀ j, K (j+2) →ₗ[ℚ] target H j)
    (ψ : ∀ j, NativeQuot H standard j →+ K (j+2))
    (hb : ∀ j, BBDR.Published.Borel H j (ρ j))
    (hg : ∀ j, BBDR.Published.Diagram H standard j (ρ j) (ψ j))

open Analytic Analytic.Binary Characters

def negative {G : Type} (b a : G → ℝ) (h : ∀ g, 0 < b g) (w D : ℝ)
    (m : ℕ) (g : G) : ℝ :=
  (deriv ((datum (h g) (a g)).zeta w D) (-((m+1:ℕ):ℂ))).re

include hb hg in
theorem ordinary_binary {G J E : Type} [Group G] [Fintype G] [Fintype J]
    [Field E] [CharZero E] [IsGalois ℚ E] [FiniteDimensional ℚ E]
    (χ : J → G →* E) (ι : E →ₐ[ℚ] ℂ)
    (σ : G → (H →+* ℂ)) (D w : ℝ) (hD : 0 < D)
    (b a : G → ℝ) (hb' : ∀ g, 0 < b g)
    (sep : Function.Injective χ) (card : Fintype.card G = Fintype.card J)
    (u : Wt i → J → E) (equiv : ∀ j (τ : E ≃ₐ[ℚ] E), ∃ e : Equiv.Perm J,
      (∀ g k, τ (χ k g) = χ (e k) g) ∧ ∀ k, τ (u j k) = u j (e k))
    (t : ∀ j : Wt i, G → K (j.val+2))
    (translate : ∀ (j : Wt i) a g, axis H j.val (σ a) (ρ j.val (t j g)) =
      axis H j.val (σ (a*g)) (ρ j.val (t j 1)))
    (ratio : ∀ (j : Wt i) k, realTransform χ ι (negative b a hb' w D j.val) k = ι (u j k) * realTransform χ ι
      (fun a => sign j.val / (2*Real.pi)^(j.val+1) * axis H j.val (σ a) (ρ j.val (t j 1))) k)
    (hη : 0 < η) :
    ∀ᶠ X in atTop, ∃ (q : ℚ) (z : CommonZ H i η), 0 < q ∧
      (∀ a ∈ z.val.val.support, admissible η X a) ∧
      (∀ j : Wt i, Allowable j.val (rationalSum q z)) ∧
      ∀ (j : Wt i) g,
        series (b g) (a g) w D (j.val+2) = 2 * sign j.val * (2*Real.pi)^(j.val+2) / ((j.val+1).factorial : ℝ) *
          D ^ ((1:ℝ)/2 - (j.val+2:ℕ)) * scaledPeriod q z j (σ g) := by
  let D' : Wt i → G → ℝ := fun j => negative b a hb' w D j.val
  let Z : Wt i → G → ℝ := fun j g => series (b g) (a g) w D (j.val+2)
  apply window_of_ratios K ρ ψ hb hg χ ι σ D D' Z sep card u equiv t translate ratio _ hη
  intro j g
  have e := (datum (hb' g) (a g)).functional_value w hD (j.val+1) (Nat.succ_pos _)
  rw [zeta_series _ _ _ _ (by omega),Complex.ofReal_re] at e
  exact e

end HigherKronecker
#print axioms HigherKronecker.ordinary_binary
