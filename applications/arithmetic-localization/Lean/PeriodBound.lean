import UnitDensity
import EulerUniform

/-! A common period supported on the frozen primes and primes of norm
at most (log X)^B has unit cost O(log X), uniformly in all exponents.
The implicit constant below is independent of B. -/
noncomputable section
open Filter Finset NumberField IsDedekindDomain SingularProduct LocalEuler
open scoped Classical Topology
set_option maxHeartbeats 1400000

namespace ArithmeticLocalization.Euler
variable (F : Type) [Field F] [NumberField F]

open Real

def density (S : Finset (Prime F)) := ∏ p ∈ S, (1 - 1 / (primeNorm F p : ℝ))

theorem density_load {S D : Finset (Prime F)} (h : S ⊆ D) :
    exp (-load F D) ≤ density F S := by
  apply le_trans _ (PrimeSieve.density F S)
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_le_neg_iff, mul_sum]
  refine le_trans (b := load F S) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity))
  intro p _
  have hq : (2 : ℝ) ≤ primeNorm F p := by exact_mod_cast primeNorm_ge_two F p
  have hp : 0 < (primeNorm F p : ℝ) := by linarith
  rw [← mul_div_assoc, mul_one]
  apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hp)
  exact Real.sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩

theorem ratio_bound {I : Ideal (𝓞 F)} [Fintype (𝓞 F ⧸ I)] (hi : I ≠ ⊥)
    {S D : Finset (Prime F)} (hs : ∀ p, p ∈ S ↔ I ≤ p.asIdeal)
    {U : Finset (Prime F)} (hu : U ⊆ S) (hd : S \ U ⊆ D)
    {t : ℝ} (ht : exp (-t) ≤ density F U) :
    Units.ratio (𝓞 F ⧸ I) ≤ exp (load F D) * exp t := by
  have h : exp (-(load F D + t)) ≤ density F S := by
    rw [neg_add, exp_add]
    refine (mul_le_mul (density_load F hd) ht (exp_pos _).le
      ((exp_pos _).le.trans (density_load F hd))).trans_eq ?_
    exact prod_sdiff hu
  rw [Real.exp_neg] at h
  rw [← exp_add, ← mul_le_mul_iff_left₀ (inv_pos.mpr (exp_pos (load F D + t))),
    mul_inv_cancel₀ (exp_pos _).ne']
  exact (mul_le_mul_of_nonneg_left h (by unfold Units.ratio; positivity)).trans_eq
    (density_eq F hi hs)

theorem polylog_density (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ U ⊆ primesUpTo F (L ^ B), exp (-log L) ≤ density F U := by
  have ht : Tendsto (fun L : ℝ => ⌊log L⌋₊) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (n : ℝ))]
      with L hL using Nat.le_floor hL
  filter_upwards [ht.eventually (PrimeSieve.density_exp F), eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4*B))] with L hh hl h₂ hb U hu
  have h₀ : 0 ≤ log L := by linarith
  have h₁ := Nat.floor_le h₀
  have hsq : L ^ B ≤ exp ((⌊log L⌋₊ : ℝ)^2) := by
    rw [Real.rpow_def_of_pos hl, Real.exp_le_exp]
    have hn : log L / 2 ≤ (⌊log L⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (log L)]
    nlinarith [mul_le_mul_of_nonneg_left hb h₀,
      pow_le_pow_left₀ (by positivity : 0 ≤ log L / 2) hn 2]
  apply le_trans (Real.exp_le_exp.mpr (neg_le_neg h₁)) (hh U ?_)
  intro p hp
  rw [mem_primesUpTo F (exp_pos _)]
  exact ((mem_primesUpTo F (rpow_pos_of_pos hl B) p).mp (hu hp)).trans hsq

theorem period (J n : ℕ) (B : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ d e, Allowed F J n X d e →
      ∀ (I : Ideal (𝓞 F)) [Fintype (𝓞 F ⧸ I)], I ≠ ⊥ →
      ∀ S : Finset (Prime F), (∀ p, p ∈ S ↔ I ≤ p.asIdeal) →
      S ⊆ primesUpTo F ((log X) ^ B) ∪ support F e →
      Units.ratio (𝓞 F ⧸ I) ≤ exp (2 * J + 1) * log X := by
  filter_upwards [tendsto_log_atTop.eventually (polylog_density F B), log_budget n,
    tendsto_log_atTop.eventually (eventually_gt_atTop 0)] with X hU hz hx d e ha I inst hi S hs h
  let U := S ∩ primesUpTo F ((log X)^B)
  have hd : S \ U ⊆ support F e := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    exact (mem_union.mp (h hp)).resolve_left fun he => hn (mem_inter.mpr ⟨hp,he⟩)
  have he := budget F ha hz
  unfold ceiling at he
  rw [exp_le_exp, add_le_add_iff_left] at he
  refine (ratio_bound F hi hs inter_subset_left hd (hU U inter_subset_right)).trans ?_
  rw [exp_log hx]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) hx.le

end ArithmeticLocalization.Euler
#print axioms ArithmeticLocalization.Euler.period
