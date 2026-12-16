import WindowAllowable
import KroneckerCharacters

/-! The simultaneous ordinary formula of Arithmetic Localization,
Corollary 11.2. The same rational coefficient and finite integral sum
work for every class and every weight from 2 to i+2. -/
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

include hb hg in
theorem ordinary_window {A : Type} (σ : A → (H →+* ℂ)) (D : ℝ)
    (deriv zeta : Wt i → A → ℝ)
    (hs : ∀ j : Wt i, SpecialVector σ (ρ j.val) (deriv j))
    (hf : ∀ (j : Wt i) a, zeta j a = (-1:ℝ)^(j.val+1) * (2*Real.pi)^(2*(j.val+2)-1) *
      D ^ ((1:ℝ)/2 - (j.val+2:ℕ)) / ((j.val+1).factorial : ℝ)^2 * deriv j a)
    (hη : 0 < η) :
    ∀ᶠ X in atTop, ∃ (q : ℚ) (z : CommonZ H i η), 0 < q ∧
      (∀ a ∈ z.val.val.support, admissible η X a) ∧
      (∀ j : Wt i, Allowable j.val (rationalSum q z)) ∧
      ∀ (j : Wt i) a,
        zeta j a = 2 * sign j.val * (2*Real.pi)^(j.val+2) / ((j.val+1).factorial : ℝ) *
          D ^ ((1:ℝ)/2 - (j.val+2:ℕ)) * scaledPeriod q z j (σ a) := by
  choose κ hκ using hs
  filter_upwards [at_large_cutoffs K ρ ψ hb hg i hη] with X hX
  obtain ⟨q,z,hq,hS,hz⟩ := hX (fun j => ((-1:ℚ)^(j.val+1)/2) • κ j)
  refine ⟨q,z,hq,hS,allowable_all q z,fun j a => normalize j.val _ _ _ _ ?_ (hf j a)⟩
  have e := shared_period K ρ ψ hg q z j (σ a)
  rw [hz,map_smul,map_smul,← Rat.cast_smul_eq_qsmul ℝ,smul_eq_mul] at e
  push_cast at e
  rw [hκ]
  change (-1:ℝ)^(j.val+1)/2 * (sign j.val / (2*Real.pi)^(j.val+1) *
    coordinate H j.val (σ a) (ρ j.val (κ j))) = _
  linear_combination sign j.val / (2*Real.pi)^(j.val+1) * e

open Characters

include hb hg in
/-- Obtain the special vectors by rational descent from character ratios
for each weight. There is no additional simultaneous spanning input. -/
theorem window_of_ratios {G J E : Type} [Group G] [Fintype G] [Fintype J]
    [Field E] [CharZero E] [IsGalois ℚ E] [FiniteDimensional ℚ E]
    (χ : J → G →* E) (ι : E →ₐ[ℚ] ℂ)
    (σ : G → (H →+* ℂ)) (D : ℝ) (deriv zeta : Wt i → G → ℝ)
    (sep : Function.Injective χ) (card : Fintype.card G = Fintype.card J)
    (u : Wt i → J → E) (equiv : ∀ j (τ : E ≃ₐ[ℚ] E), ∃ e : Equiv.Perm J,
      (∀ g k, τ (χ k g) = χ (e k) g) ∧ ∀ k, τ (u j k) = u j (e k))
    (t : ∀ j : Wt i, G → K (j.val+2))
    (translate : ∀ (j : Wt i) a g, axis H j.val (σ a) (ρ j.val (t j g)) =
      axis H j.val (σ (a*g)) (ρ j.val (t j 1)))
    (ratio : ∀ (j : Wt i) k, realTransform χ ι (deriv j) k = ι (u j k) * realTransform χ ι
      (fun a => sign j.val / (2*Real.pi)^(j.val+1) * axis H j.val (σ a) (ρ j.val (t j 1))) k)
    (hf : ∀ (j : Wt i) a, zeta j a = (-1:ℝ)^(j.val+1) * (2*Real.pi)^(2*(j.val+2)-1) *
      D ^ ((1:ℝ)/2 - (j.val+2:ℕ)) / ((j.val+1).factorial : ℝ)^2 * deriv j a)
    (hη : 0 < η) :
    ∀ᶠ X in atTop, ∃ (q : ℚ) (z : CommonZ H i η), 0 < q ∧
      (∀ a ∈ z.val.val.support, admissible η X a) ∧
      (∀ j : Wt i, Allowable j.val (rationalSum q z)) ∧
      ∀ (j : Wt i) a,
        zeta j a = 2 * sign j.val * (2*Real.pi)^(j.val+2) / ((j.val+1).factorial : ℝ) *
          D ^ ((1:ℝ)/2 - (j.val+2:ℕ)) * scaledPeriod q z j (σ a) :=
  ordinary_window K ρ ψ hb hg σ D deriv zeta (fun j => special χ ι σ (ρ j.val) (deriv j)
    sep card (u j) (equiv j) (t j) (translate j) (ratio j)) hf hη

end HigherKronecker
#print axioms HigherKronecker.ordinary_window
#print axioms HigherKronecker.window_of_ratios
