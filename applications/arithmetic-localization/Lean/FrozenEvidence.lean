import FreeBlocks
import TraceRegular
import OutsideDecay

/-! Collect all arithmetic inputs of §6 from the per-position
hypotheses. The product recorded in Frozen is the ideal of exactly
the prescribed factors, with multiplicities. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

open Euler SingularProduct Lifts
variable {X T b E Δ B : ℝ} {J K r n : ℕ} {p : Trial F} {d e : MainData.Coeff F}

structure Frozen (d e : MainData.Coeff F) (J n : ℕ) (X : ℝ) where
  index : Type
  W : Finset index
  Q : index → Ideal (𝓞 F)
  nz : ∀ i, Q i ≠ ⊥
  eq : principal e = principal d * ∏ i ∈ W, Q i
  count : W.card ≤ 2*n
  length : ∀ i ∈ W, (ProductFibers.omega (Q i) : ℝ) ≤ 20 * log (log X)
  range : ∀ i ∈ W, ∀ q ∈ divisors (Q i) (nz i),
    rough X < primeNorm F q ∧ (primeNorm F q : ℝ) ≤ X
  supportBound : (support F d).card ≤ J
  smooth : support F d ⊆ primesUpTo F X

theorem Blocks.norms (h : Blocks p K r X T b E B) (hx : 0 < X) :
    Canonical.size p.e ≤ X^(3*(K:ℝ)) := by
  rw [Canonical.size, ← Ideal.span_singleton_mul_span_singleton,
    ← Ideal.span_singleton_mul_span_singleton,map_mul,map_mul,Nat.cast_mul,Nat.cast_mul]
  have he : X^(3*(K:ℝ)) = X^(K:ℝ) * X^(K:ℝ) * X^(K:ℝ) := by
    rw [← Real.rpow_add hx,← Real.rpow_add hx]; congr 1; ring
  rw [he]
  exact mul_le_mul (mul_le_mul h.x.size h.y.size (Nat.cast_nonneg _) (by positivity))
    h.z.size (Nat.cast_nonneg _) (by positivity)

theorem Frozen.allowed (f : Frozen d e J n X) (hx : 0 < X) (hl : 1 ≤ log X) :
    Allowed F J n X d e ∧ support F e ⊆ primesUpTo F X :=
  prescribed hx (log_nonneg hl) f.supportBound f.smooth f.count f.nz f.eq f.length f.range

theorem Frozen.norm (f : Frozen d e J n X) :
    (Ideal.absNorm (principal d):ℝ) ≤ Canonical.size e := by
  have h : principal e ≤ principal d := Ideal.dvd_iff_le.mp ⟨_,f.eq⟩
  exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (principal_ne e))) (Ideal.absNorm_dvd_absNorm_of_le h))

theorem section_six (F : Type) [Field F] [NumberField F] (K r J n : ℕ)
    (hb : 1 ≤ b) (he : 0 ≤ E) (hΔ : (r:ℝ)*E+1 ≤ Δ) (hB : 0 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ (p : Trial F) (d : MainData.Coeff F) (T : ℝ),
      Blocks p K r X T b E B → Frozen d p.e J n X →
      p.a.Regular ∧ p.Grouped X Δ (exponent J n) B := by
  filter_upwards [reduce F K r B hb he hΔ,from_pointwise (F := F) K Δ B J n,
    TraceArcs.regular F (Nat.cast_nonneg K) hB,eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with X hu hg hs hx hl p d T h f
  have hn := h.norms hx
  constructor
  · rw [h.shape]
    exact hs p.e _ h.pos hn h.big
  · have hq : (∏ i ∈ f.W, f.Q i) ≠ ⊥ := prod_ne_zero_iff.mpr (fun i _ => f.nz i)
    exact hg p d _ hq f.eq f.supportBound (f.norm.trans hn)
      (prescribed_omega f.Q (log_nonneg hl) f.count (fun i _ => f.nz i) f.length)
      _ (by positivity) (hu p T h)

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.Frozen.allowed
#print axioms ArithmeticLocalization.Frequency.Factors.section_six
