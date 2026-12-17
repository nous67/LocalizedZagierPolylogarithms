import SimultaneousColor
import VarianceScale
import PrescribedPrimes
import PrimeIncidence
import TileLaws

/-! Instantiate the uniform coloring space by the actual prime ideals
of norm at most X. Zero weights on the unassigned candidates are allowed. -/

noncomputable section
open Finset Real Function Filter NumberField SingularProduct
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
namespace ArithmeticLocalization.Assignment
open ArithmeticLocalization.Frequency ColorVariance
variable {F C : Type} [Field F] [NumberField F] [Fintype C] [Nonempty C] [DecidableEq C]
    {X T b : ℝ} {S : Finset (𝓞 F)} {w : S → ℝ}


abbrev Palette (F : Type) [Field F] [NumberField F] (X : ℝ) := ↥(primesUpTo F X)

def factors (X : ℝ) (x : S) : Finset (Palette F X) :=
  univ.filter fun p => x.val ∈ p.val.asIdeal

structure Candidates (X T b : ℝ) (S : Finset (𝓞 F)) (w : S → ℝ) : Prop where
  scale : 0 < T
  radius : 0 ≤ b
  nonzero : ∀ x ∈ S, x ≠ 0
  rough : ∀ x ∈ S, RoughPrime.rough F (Euler.rough X) x
  smooth : ∀ x ∈ S, ∀ p : Euler.Prime F, x ∈ p.asIdeal → p ∈ primesUpTo F X
  omega : ∀ x ∈ S, (ProductFibers.omega (Ideal.span {x}) : ℝ) ≤ 20*log (log X)
  box : ∀ x ∈ S, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ b*T
  nonneg : ∀ x, 0 ≤ w x
  mass : ∑ x, w x ≤ 2
  atom : ∀ x, w x ≤ log X / T^Module.finrank ℚ F

theorem Candidates.arity (h : Candidates X T b S w) (x : S) :
    ((factors X x).card:ℝ) ≤ 20 * log (log X) := by
  have hn := mt Ideal.span_singleton_eq_bot.mp (h.nonzero x x.property)
  refine le_trans (Nat.cast_le.mpr (le_trans ?_ (card_le_omega hn))) (h.omega x x.property)
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro p hp
  apply (mem_divisors hn _).mpr
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact (mem_filter.mp hp).2

theorem Candidates.multiples (h : Candidates X T b S w) (hl : 0 ≤ log X) (p : Palette F X) :
    incidence (factors X) w p ≤ (4*b)^Module.finrank ℚ F * log X / Euler.rough X := by
  simpa only [incidence,factors,mem_filter,mem_univ,true_and] using
    PrimeIncidence.bound S (show 0 < Euler.rough X from exp_pos _) h.scale h.radius hl
      h.nonzero h.rough h.box w h.atom p.val

omit [Nonempty C] in
theorem Candidates.separation (h : Candidates X T b S w) (c : Palette F X → C)
    {i j : C} (hne : i ≠ j) (x y : S)
    (hx : 0 < kept (factors X) w c i x) (hy : 0 < kept (factors X) w c j y) :
    IsCoprime x.val y.val := by
  apply TileLaws.coprime (h.nonzero x.val x.property)
  intro p h₁ h₂
  let q : Palette F X := ⟨p,h.smooth _ x.property p h₁⟩
  have aux (z : S) (k : C) (hz : 0 < kept (factors X) w c k z) (hp : z.val ∈ p.asIdeal) :
      c q = k := by
    rw [kept,multiplier_eq] at hz
    split at hz
    · rename_i hh
      exact hh q (mem_filter.mpr ⟨mem_univ _,hp⟩)
    · simp at hz
  exact hne ((aux x i hx h₁).symm.trans (aux y j hy h₂))

end ArithmeticLocalization.Assignment
#print axioms ArithmeticLocalization.Assignment.Candidates.arity
#print axioms ArithmeticLocalization.Assignment.Candidates.multiples
#print axioms ArithmeticLocalization.Assignment.Candidates.separation
