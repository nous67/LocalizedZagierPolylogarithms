import FrozenUnitAverage
import ArcCutoff
import ArcTest

/-!
# Removing prescribed factors from the major-arc main term

A modulus sharing a prime with a prescribed rough value is discarded.
Elsewhere the prescribed values are units, so they can be removed
before applying the singular-series tail estimate for fixed coefficients.
-/
noncomputable section
open NumberField Finset SingularProduct LocalEuler
open scoped Classical
namespace ArcReplace

variable {F : Type} [Field F] [NumberField F]

def principal (W : ℝ) (q : Ideal (𝓞 F)) (a b c : 𝓞 F) : ℂ :=
  if ArcTest.Large W q then 0 else idealTerm F q a b c

variable (F)

/-- Any prime shared with a rough value is above the cutoff. -/
theorem large_of_hit (W : ℝ) (q : Ideal (𝓞 F)) (z : 𝓞 F) (hr : RoughPrime.rough F W z)
    (p : RoughPrime.Pr F) (hq : q ≤ p.asIdeal) (hz : z ∈ p.asIdeal) : ArcTest.Large W q := by
  refine ⟨p,hq,lt_of_not_ge fun hn => ?_⟩
  have hw : 0 < W := lt_of_lt_of_le
    (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (primeNorm_ge_two F p))) hn
  exact hr p ((mem_primesUpTo F hw p).mpr hn) hz

/-- No disjointness assumption on the three sets is needed. -/
theorem eq {C : Type*} [DecidableEq C] (W : ℝ) (q : Ideal (𝓞 F)) (hq : q ≠ ⊥)
    (a b c : 𝓞 F) (Tx Ty Tz : Finset C) (z : C → 𝓞 F)
    (hr : ∀ j ∈ Tx ∪ Ty ∪ Tz, RoughPrime.rough F W (z j)) :
    principal W q (a * ∏ j ∈ Tx, z j) (b * ∏ j ∈ Ty, z j) (c * ∏ j ∈ Tz, z j) =
      principal W q a b c := by
  by_cases hl : ArcTest.Large W q
  · simp only [principal, if_pos hl]
  simp only [principal, if_neg hl]
  have hu (T : Finset C) (ht : T ⊆ Tx ∪ Ty ∪ Tz) :
      IsUnit (Ideal.Quotient.mk q (∏ j ∈ T, z j)) := by
    rw [map_prod, IsUnit.prod_iff]
    exact fun j hj => ArcCutoff.unit F hq hl (hr j (ht hj))
  exact FrozenUnitAverage.term F q hq a b c _ _ _
    (hu Tx (subset_union_left.trans subset_union_left))
    (hu Ty (subset_union_right.trans subset_union_left))
    (hu Tz subset_union_right)

/-- Sum the principal terms over an unfiltered finite set of conductors. -/
theorem sum_principal (W : ℝ) (V : Finset (Ideal (𝓞 F))) (a b c : 𝓞 F) :
    (∑ q ∈ V, principal W q a b c) =
      ∑ q ∈ V with ArcCutoff.small F W q, idealTerm F q a b c := by
  rw [sum_filter]
  refine sum_congr rfl fun q _ => ?_
  by_cases hl : ArcTest.Large W q
  · exact (if_pos hl).trans (if_neg (show ¬ ArcCutoff.small F W q from fun hs => hs hl)).symm
  · exact (if_neg hl).trans (if_pos (show ArcCutoff.small F W q from hl)).symm

/-- Only the fixed coefficients occur in the tail constant. -/
theorem tail {W X : ℝ} (a b c : 𝓞 F) (h : a * b * c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h₂ : ∀ p, primeNorm F p = 2 → a * b * c ∈ p.asIdeal)
    (V : Finset (Ideal (𝓞 F))) (hX : 0 < X) (hxw : X ≤ W)
    (hinc : ∀ q : Ideal (𝓞 F), q ≠ ⊥ → (Ideal.absNorm q : ℝ) ≤ X → q ∈ V)
    (hv : ∀ q ∈ V, q ≠ ⊥) :
    ‖((∏' p, (1 + correction (primeNorm F) (exceptional F h) p) : ℝ) : ℂ) -
      ∑ q ∈ V, principal W q a b c‖ ≤
      (∑' I, ‖idealTerm F I a b c‖ * Real.sqrt (Ideal.absNorm I)) / Real.sqrt X := by
  rw [sum_principal]
  exact ArcCutoff.tail F a b c h hab hac hbc h₂ V hX hxw hinc hv

end ArcReplace
#print axioms ArcReplace.large_of_hit
#print axioms ArcReplace.eq
#print axioms ArcReplace.sum_principal
#print axioms ArcReplace.tail
