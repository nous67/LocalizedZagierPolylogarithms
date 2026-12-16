import MovingEuler

/-! Truncation and prescribed-prime stability, including the actual ideal
sums used by the main project. -/
noncomputable section
open Filter Finset NumberField IsDedekindDomain SingularProduct LocalEuler
open scoped Classical Topology
set_option maxHeartbeats 1400000

namespace ArithmeticLocalization.Euler
variable (F : Type) [Field F] [NumberField F]

def support (d : MainData.Coeff F) : Finset (Prime F) := exceptional F d.ne

theorem covered (d : MainData.Coeff F) : covers F (support F d) :=
  fun p hp => (mem_exceptional F d.ne p).mpr (d.two p hp)

theorem moment_eq (d : MainData.Coeff F) :
    MainData.moment d = SingularProduct.moment (primeNorm F) (support F d) := by
  unfold MainData.moment
  rw [← (modulus_injective F).tsum_eq (by
    intro I hI
    by_contra he
    apply hI
    dsimp only
    rw [outside_squarefree F d.ab I he, norm_zero, zero_mul])]
  simp only [support, squarefree F _ d.ab d.ac d.bc (mem_exceptional F d.ne)]
  simp only [Complex.norm_real, Real.norm_eq_abs, modulus, map_prod, Nat.cast_prod,
    primeNorm, conductorNorm, SingularProduct.moment]

theorem norms_le (S : Finset (Prime F)) (hs : covers F S) :
    (∑' s, |coefficient (primeNorm F) S s|) ≤ Real.exp (base F + load F S) := by
  have h := numberField F S hs
  apply le_trans _ (halfMoment F S)
  refine h.absolute.tsum_le_tsum (fun s => ?_) h.weighted
  apply le_mul_of_one_le_right (abs_nonneg _)
  rw [Real.one_le_sqrt, conductorNorm]
  calc
    (1 : ℝ) = ∏ _ ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) (fun p _ => by
      exact_mod_cast (show 1 ≤ primeNorm F p from le_trans (by norm_num) (primeNorm_ge_two F p)))

theorem upper (S : Finset (Prime F)) (hs : covers F S) :
    value F S ≤ Real.exp (base F + load F S) := by
  have h := numberField F S hs
  rw [value, h.expansion]
  exact (h.absolute.of_abs.tsum_le_tsum (fun _ => le_abs_self _) h.absolute).trans
    (norms_le F S hs)

theorem stable {S T : Finset (Prime F)} (hs : covers F S) (ht : covers F T)
    {W : ℝ} (hW : 0 < W) (same : ∀ p, (primeNorm F p : ℝ) ≤ W → (p ∈ S ↔ p ∈ T)) :
    |value F S - value F T| ≤
      (Real.exp (base F + load F S) + Real.exp (base F + load F T)) / Real.sqrt W := by
  have eq : (∏ p ∈ primesUpTo F W, (1 + correction (primeNorm F) S p)) =
      ∏ p ∈ primesUpTo F W, (1 + correction (primeNorm F) T p) := by
    refine prod_congr rfl fun p hp => ?_
    simp only [correction, same p ((mem_primesUpTo F hW p).mp hp)]
  have h₁ := prime_error F S hs hW
  rw [eq] at h₁
  have h₂ := prime_error F T ht hW
  rw [add_div]
  refine (abs_sub_le _ _ _).trans (add_le_add
    (h₁.trans (div_le_div_of_nonneg_right (halfMoment F S) (Real.sqrt_nonneg _))) ?_)
  rw [abs_sub_comm]
  exact h₂.trans (div_le_div_of_nonneg_right (halfMoment F T) (Real.sqrt_nonneg _))

theorem actual (d : MainData.Coeff F) (u : Finset (Ideal (𝓞 F))) {B : ℝ}
    (hB : 0 < B) (hu : ∀ I ≠ (⊥ : Ideal (𝓞 F)), (Ideal.absNorm I : ℝ) ≤ B → I ∈ u) :
    ‖MainData.series d - ∑ I ∈ u, idealTerm F I d.a d.b d.c‖ ≤
      Real.exp (base F + load F (support F d)) / Real.sqrt B := by
  have hu' : ∀ I ∉ insert (⊥ : Ideal (𝓞 F)) u, B ≤ (Ideal.absNorm I : ℝ) := by
    intro I hI
    simp only [mem_insert, not_or] at hI
    exact le_of_not_ge fun h => hI.2 (hu I hI.1 h)
  have h := ideal_error F d.ne d.ab d.ac d.bc d.two _ hB hu'
  change ‖MainData.series d - _‖ ≤ MainData.moment d / Real.sqrt B at h
  rw [moment_eq] at h
  have eq : (∑ I ∈ insert (⊥ : Ideal (𝓞 F)) u, idealTerm F I d.a d.b d.c) =
      ∑ I ∈ u, idealTerm F I d.a d.b d.c := by
    by_cases hbot : (⊥ : Ideal (𝓞 F)) ∈ u
    · rw [insert_eq_of_mem hbot]
    rw [sum_insert hbot]
    simp [idealTerm]
  rw [eq] at h
  exact h.trans (div_le_div_of_nonneg_right (halfMoment F _) (Real.sqrt_nonneg _))

theorem prescribed (d e : MainData.Coeff F) (u : Finset (Ideal (𝓞 F))) {B : ℝ}
    (hB : 0 < B) (hu : ∀ I ≠ (⊥ : Ideal (𝓞 F)), (Ideal.absNorm I : ℝ) ≤ B → I ∈ u)
    {W : ℝ} (hW : 0 < W)
    (hs : ∀ p, (primeNorm F p : ℝ) ≤ W → (p ∈ support F d ↔ p ∈ support F e)) :
    ‖(∑ I ∈ u, idealTerm F I e.a e.b e.c) - MainData.series d‖ ≤
      Real.exp (base F + load F (support F e)) / Real.sqrt B +
        (Real.exp (base F + load F (support F d)) +
          Real.exp (base F + load F (support F e))) / Real.sqrt W := by
  rw [norm_sub_rev]
  rw [← dist_eq_norm]
  refine (dist_triangle _ (MainData.series e) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  rw [add_comm (Real.exp _ / _)]
  refine add_le_add ?_ (actual F e u hB hu)
  rw [MainData.series, MainData.series, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact stable F (covered F d) (covered F e) hW hs

end ArithmeticLocalization.Euler
#print axioms ArithmeticLocalization.Euler.prescribed
#print axioms ArithmeticLocalization.Euler.upper
