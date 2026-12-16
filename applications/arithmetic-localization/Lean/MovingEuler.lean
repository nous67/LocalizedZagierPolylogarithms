import MainData
import Mathlib

/-! Uniform Euler estimates for Arithmetic Localization §8.3.
The half moment pays for an exceptional prime of norm Q at cost at most
2 / √Q. This also allows a growing set of prescribed large primes. -/

noncomputable section
open Filter Finset NumberField IsDedekindDomain SingularProduct LocalEuler
open scoped Classical Topology
set_option maxHeartbeats 1400000

namespace ArithmeticLocalization.Euler
variable (F : Type) [Field F] [NumberField F]

abbrev Prime := HeightOneSpectrum (𝓞 F)

def base : ℝ := ∑' p, |correction (primeNorm F) ∅ p| * Real.sqrt (primeNorm F p)

def load (S : Finset (Prime F)) : ℝ := ∑ p ∈ S, 2 / Real.sqrt (primeNorm F p)

def value (S : Finset (Prime F)) : ℝ := ∏' p, (1 + correction (primeNorm F) S p)

def covers (S : Finset (Prime F)) : Prop := ∀ p, primeNorm F p = 2 → p ∈ S

theorem weight_le (S : Finset (Prime F)) (p : Prime F) (hp : p ∈ S) :
    |correction (primeNorm F) S p| * Real.sqrt (primeNorm F p) ≤
      2 / Real.sqrt (primeNorm F p) := by
  have ht : (2 : ℝ) ≤ primeNorm F p := by exact_mod_cast primeNorm_ge_two F p
  have hq : 0 < (primeNorm F p : ℝ) := by linarith
  have hm : 0 < (primeNorm F p : ℝ) - 1 := by linarith
  rw [correction, if_pos hp, abs_of_pos (inv_pos.mpr hm),
    le_div_iff₀ (Real.sqrt_pos.mpr hq), mul_assoc, ← sq, Real.sq_sqrt hq.le,
    inv_mul_le_iff₀ hm]
  linarith

theorem cost (S u : Finset (Prime F)) :
    (∑ p ∈ u, |correction (primeNorm F) S p| * Real.sqrt (primeNorm F p)) ≤
      base F + load F S := by
  have hz := (ideal_series F (3 / 2 : ℝ) (by norm_num)).comp_injective
    (i := fun p : Prime F => p.asIdeal) (fun _ _ e => HeightOneSpectrum.ext e)
  have hb := weighted_correction_summable ∅ (primeNorm_ge_two F) hz
  unfold base load
  rw [← sum_inter_add_sum_diff u S, add_comm (∑ _ ∈ u ∩ S, _)]
  apply add_le_add
  · refine le_trans ?_ (hb.sum_le_tsum (u \ S) (fun p _ => by positivity))
    apply sum_le_sum
    intro p hp
    simp only [correction, if_neg (mem_sdiff.mp hp).2, notMem_empty, ↓reduceIte, le_refl]
  · exact (sum_le_sum (fun p hp => weight_le F S p (mem_inter.mp hp).2)).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity))

theorem halfMoment (S : Finset (Prime F)) :
    SingularProduct.moment (primeNorm F) S ≤ Real.exp (base F + load F S) := by
  let w (p : Prime F) := |correction (primeNorm F) S p| * Real.sqrt (primeNorm F p)
  have hw (p : Prime F) : 0 ≤ w p := by unfold w; positivity
  unfold SingularProduct.moment
  refine tsum_le_of_sum_le' (Real.exp_pos _).le fun A => ?_
  let u := A.biUnion id
  have sub : A ⊆ u.powerset := fun s hs =>
    mem_powerset.mpr (fun p hp => mem_biUnion.mpr ⟨s, hs, hp⟩)
  calc
    _ = ∑ s ∈ A, ∏ p ∈ s, w p := by
      simp only [w, prod_mul_distrib, ← abs_prod, coefficient, sqrt_conductor]
    _ ≤ ∑ s ∈ u.powerset, ∏ p ∈ s, w p :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => prod_nonneg fun p _ => hw p)
    _ = ∏ p ∈ u, (1 + w p) := (prod_one_add u).symm
    _ ≤ ∏ p ∈ u, Real.exp (w p) := prod_le_prod
      (fun p _ => add_nonneg zero_le_one (hw p))
      (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (w p))
    _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr (cost F S u)

theorem value_mono {S T : Finset (Prime F)} (hS : covers F S) (h : S ⊆ T) :
    value F S ≤ value F T := by
  have hT : covers F T := fun p hp => h (hS p hp)
  apply le_of_tendsto_of_tendsto' (numberField F S hS).converges.hasProd
    (numberField F T hT).converges.hasProd
  intro u
  refine prod_le_prod (fun p _ => (factor_pos (primeNorm_ge_two F) hS p).le) ?_
  intro p _
  have ht : (2 : ℝ) ≤ primeNorm F p := by exact_mod_cast primeNorm_ge_two F p
  have hm : 0 < (primeNorm F p : ℝ) - 1 := by linarith
  by_cases hp : p ∈ S
  · simp [correction, hp, h hp]
  by_cases hp' : p ∈ T
  · simp only [correction, if_neg hp, if_pos hp', add_le_add_iff_left]
    exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
  simp [correction, hp, hp']

theorem floor_covers : covers F (primesUpTo F 2) := by
  intro p hp
  rw [mem_primesUpTo F (by norm_num), hp]
  norm_num

theorem lower (S : Finset (Prime F)) (hS : covers F S) :
    0 < value F (primesUpTo F 2) ∧ value F (primesUpTo F 2) ≤ value F S := by
  refine ⟨(numberField F _ (floor_covers F)).positive, value_mono F (floor_covers F) ?_⟩
  intro p hp
  have hh := (mem_primesUpTo F (by norm_num : (0:ℝ) < 2) p).mp hp
  exact hS p (le_antisymm (by exact_mod_cast hh) (primeNorm_ge_two F p))

end ArithmeticLocalization.Euler

#print axioms ArithmeticLocalization.Euler.halfMoment
#print axioms ArithmeticLocalization.Euler.lower
