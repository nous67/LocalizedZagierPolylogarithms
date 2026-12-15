import RoughPrime
import TileScales

/-!
# The large prime divisors of one exceptional conductor

An ordinary ideal q of norm at most H^B can remove at most 10 B t
distinct prime divisors above W. We use the squarefree ideal generated
by this finite set, so the estimate needs no choice of generators.
-/

noncomputable section
open scoped Classical
open NumberField RoughPrime LocalEuler Finset
namespace LargeDivisors

variable (F : Type) [Field F] [NumberField F]

def big (W : ℝ) (q : Ideal (𝓞 F)) : Finset (Pr F) :=
  if h : q ≠ ⊥ then
    (Ideal.finite_factors (I := q) h).toFinset.filter (fun p => W < (Ideal.absNorm p.asIdeal : ℝ))
  else ∅

theorem mem (W : ℝ) {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) (p : Pr F) :
    p ∈ big F W q ↔ W < (Ideal.absNorm p.asIdeal : ℝ) ∧ q ≤ p.asIdeal := by
  rw [big, dif_pos hq, mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq,
    Ideal.dvd_iff_le, and_comm]

theorem norm_power {W : ℝ} (hW : 0 ≤ W) {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) :
    W ^ (big F W q).card ≤ (Ideal.absNorm q : ℝ) := by
  have hle : q ≤ modulus F (big F W q) := by
    rw [modulus_eq]
    exact le_iInf (fun p => ((mem F W hq p.val).mp p.property).2)
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq)
  have hn := Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le hle)
  refine le_trans ?_ (show (Ideal.absNorm (modulus F (big F W q)) : ℝ) ≤
    (Ideal.absNorm q : ℝ) from by exact_mod_cast hn)
  rw [norm_product, ← Finset.prod_const]
  exact prod_le_prod (fun _ _ => hW) (fun p h => ((mem F W hq p).mp h).1.le)

theorem count_exact {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) (t B : ℕ) (ht : 0 < t)
    (hn : (Ideal.absNorm q : ℝ) ≤ (TileScales.height t)^B) :
    (big F (Real.exp ((t:ℝ)^2)) q).card ≤ 10*B*t := by
  have he := (norm_power F (Real.exp_pos ((t:ℝ)^2)).le hq).trans hn
  rw [TileScales.height, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp] at he
  have hp : 0 < (t:ℝ)^2 := by positivity
  have h : ((big F (Real.exp ((t:ℝ)^2)) q).card:ℝ) ≤ 10*(B:ℝ)*t := by
    apply le_of_mul_le_mul_right _ hp
    refine le_trans he (le_of_eq ?_)
    ring
  exact_mod_cast h

theorem count {q : Ideal (𝓞 F)} (hq : q ≠ ⊥) (t B : ℕ) (ht : 0 < t)
    (hn : (Ideal.absNorm q : ℝ) ≤ (TileScales.height t)^B) :
    (big F (Real.exp ((t:ℝ)^2)) q).card ≤ 10*B*t+1 :=
  (count_exact F hq t B ht hn).trans (Nat.le_succ _)

end LargeDivisors
#print axioms LargeDivisors.mem
#print axioms LargeDivisors.norm_power
#print axioms LargeDivisors.count_exact
#print axioms LargeDivisors.count
