import AdmittedPeriods

/-! Pointwise decay at the moment exponents of Proposition 7.2. The
common period gives a cost of order L^(1/2) in each of three factors.
We round the resulting L^(-21/2) up to L^(-10). -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

open Euler SingularProduct LocalEuler Real Filter Topology
variable {d e : MainData.Coeff F} {L : ℝ}

def rate (J : ℕ) (X : ℝ) := 7 * exp (2 * J + 1)^2 / log X ^ 10

theorem rate_zero (J : ℕ) : Tendsto (rate J) atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop).const_div_atTop _

theorem scale (J : ℕ) {X M : ℝ} (hx : 1 ≤ log X) (hm : 0 ≤ M) :
    7 * (cost J X * M)^2 * (cost J X * (M / log X ^ 12)) ≤ rate J X * M^3 := by
  let C := exp (2 * J + 1)
  have hc : 1 ≤ C := Real.one_le_exp_iff.mpr (by positivity)
  have hl : 0 < log X := by linarith
  have hu : 1 ≤ C * log X := one_le_mul_of_one_le_of_one_le hc hx
  have hs : cost J X ^ 2 = C * log X := Real.sq_sqrt (by linarith)
  have hb : cost J X ≤ C * log X := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [mul_pow, hs]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ M / log X ^ 12))
    (by positivity : 0 ≤ 7 * (C * log X * M ^ 2))).trans ?_
  change _ ≤ 7 * C^2 / log X ^ 10 * M^3
  exact le_of_eq (by field_simp)

def blockSum (V : Finset (Ideal (𝓞 F))) (e : MainData.Coeff F) :=
  ∑ q ∈ V, idealTerm F q e.a e.b e.c

theorem all_norms (e : MainData.Coeff F) :
    (∑' q, ‖idealTerm F q e.a e.b e.c‖) =
      ∑' s, |coefficient (primeNorm F) (support F e) s| := by
  rw [← (modulus_injective F).tsum_eq (by
    intro J hJ
    by_contra he
    apply hJ
    dsimp only
    rw [outside_squarefree F e.ab J he, norm_zero])]
  simp only [support, squarefree F _ e.ab e.ac e.bc (mem_exceptional F e.ne),
    Complex.norm_real, Real.norm_eq_abs]

theorem norm_bound (V : Finset (Ideal (𝓞 F))) (e : MainData.Coeff F) :
    ‖blockSum V e‖ ≤ exp (base F + load F (support F e)) := by
  have ht := (singular_series F e.ne e.ab e.ac e.bc e.two).2.2.1
  refine (norm_sum_le _ _).trans ((ht.sum_le_tsum V (fun _ _ => norm_nonneg _)).trans ?_)
  rw [all_norms]
  exact norms_le F _ (covered F e)

theorem series_bound {d : MainData.Coeff F} {J : ℕ} (hd : (support F d).card ≤ J) :
    ‖MainData.series d‖ ≤ ceiling F J := by
  obtain ⟨h,h₁,h₂⟩ := bounded F J d hd
  change ‖(value F (support F d) : ℂ)‖ ≤ _
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h.trans_le h₁)]

structure Section (F : Type) [Field F] [NumberField F] where
  V : Finset (Ideal (𝓞 F))
  x : Draw F
  y : Draw F
  z : Draw F

def Section.product (s : Section F) := s.x.mass * s.y.mass * s.z.mass

def Section.sum (s : Section F) (e : MainData.Coeff F) := raw s.V e s.x s.y s.z

/-- No moment bound is required outside the arcs. -/
def Section.Valid (s : Section F) (e : MainData.Coeff F) (B X M : ℝ) :=
  let L := (log X)^B
  CenterFamily.Candidates L s.V e.a e.b e.c ∧
    (s.V.Nonempty → ∀ u ∈ ({s.x,s.y,s.z} : Finset (Draw F)),
      Avoids u (primesUpTo F L ∪ support F e) ∧
      Moments (family e L) u M (M / log X ^ 12))

theorem Section.empty (s : Section F) (e : MainData.Coeff F) (hv : ¬s.V.Nonempty) :
    s.sum e = 0 ∧ blockSum s.V e = 0 := by
  simp [Section.sum, raw, blockSum, not_nonempty_iff_eq_empty.mp hv]

theorem pointwise (J n : ℕ) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ d e, Allowed F J n X d e → ∀ M : ℝ, 0 ≤ M →
      ∀ s : Section F, s.Valid e B X M →
      ‖s.sum e - blockSum s.V e * s.product‖ ≤ rate J X * M^3 ∧
      ‖s.sum e‖ ≤ (1 + ceiling F J) * M^3 := by
  filter_upwards [replacement (F := F) J n B, log_budget n,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (rate_zero J).eventually (ge_mem_nhds zero_lt_one)] with X h hb hx h₀ d e ha M hm s hs
  have hC : 0 < ceiling F J := exp_pos _
  have hr : 0 ≤ rate J X := by unfold rate; positivity
  by_cases hv : s.V.Nonempty
  · have hu := hs.2 hv
    have he := (h d e ha s.V hs.1 M (M / log X ^ 12) (by positivity)
      (div_le_self hm (one_le_pow₀ hx)) s.x s.y s.z hu).trans (scale J hx hm)
    refine ⟨he, ?_⟩
    have hpr : ‖s.product‖ ≤ M^3 := by
      rw [Section.product, norm_mul, norm_mul, pow_succ, sq]
      exact mul_le_mul (mul_le_mul (hu s.x (by simp)).2.main (hu s.y (by simp)).2.main
        (norm_nonneg _) hm) (hu s.z (by simp)).2.main (norm_nonneg _) (by positivity)
    have hq := (norm_bound s.V e).trans (budget F ha hb)
    rw [add_mul]
    refine (norm_le_norm_sub_add (s.sum e) (blockSum s.V e * s.product)).trans (add_le_add
      (he.trans (mul_le_mul_of_nonneg_right h₀ (by positivity))) ?_)
    rw [norm_mul]
    exact mul_le_mul hq hpr (norm_nonneg _) hC.le
  · obtain ⟨h₁,h₂⟩ := s.empty e hv
    rw [h₁,h₂,zero_mul,sub_zero,norm_zero]
    constructor <;> positivity

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.pointwise
#print axioms ArithmeticLocalization.Frequency.series_bound
