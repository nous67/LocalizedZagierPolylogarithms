import JointCube

/-!
# Precision on the joint cube

The approximation degree, single-atom tolerance and test budget all
depend on the requested accuracy and the permitted growth of the test.
They do not depend on the frozen values.
-/
noncomputable section
open Filter Real Finset
open scoped Classical unitInterval
namespace JointPrecision
open JointCube BernsteinCount
set_option maxHeartbeats 1600000

def Admissible {V : Type*} [MetricSpace V] (T : ℝ) (f : C(V,ℝ)) : Prop :=
  (∀ x, |f x| ≤ T) ∧ ∀ x y, |f x-f y| ≤ T * dist x y

theorem square {D : Type} [Fintype D] (x y : D → I) :
    dist x y ^ 2 ≤ ∑ i, ((x i:ℝ)-(y i:ℝ))^2 := by
  have hs : 0 ≤ ∑ i, ((x i:ℝ)-(y i:ℝ))^2 := by positivity
  apply (Real.le_sqrt (by positivity) hs).mp
  refine (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr fun i => ?_
  rw [Subtype.dist_eq, Real.dist_eq]
  apply (Real.le_sqrt (abs_nonneg _) hs).mpr
  rw [sq_abs]
  exact single_le_sum (f := fun j => ((x j:ℝ)-(y j:ℝ))^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

variable (ι : Type) [Fintype ι] (k l m : ℕ)
theorem scaled {n : ℕ} (hn : n ≠ 0)
    (L R : C(Box ι k l m,ℝ) →ₗ[ℝ] ℝ) (hL : Positive L) (hR : Positive R)
    {U B T : ℝ} (hu : 1 ≤ U) (ht : 0 < T)
    (hd : Fintype.card (Dim ι k l m)*U^2 ≤ (n:ℝ)) (hb : R 1 ≤ B)
    (ha : ∀ a, |L (atom (proj ι k l m) n a) - R (atom (proj ι k l m) n a)| ≤
      1 / (U * ((n:ℝ)+1)^Fintype.card (Dim ι k l m)))
    (f : C(Box ι k l m,ℝ)) (hf : Admissible T f) :
    |L f - R f| ≤ T * ((2*B+2)/U) := by
  let g := T⁻¹ • f
  have hg (x) : |g x| ≤ 1 := by
    change |T⁻¹*f x| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht,mul_one]
    exact hf.1 x
  have hl (x y) : (g x - g y)^2 ≤ ∑ i, ((x i:ℝ)-(y i:ℝ))^2 := by
    refine le_trans ?_ (square x y)
    rw [← sq_abs]
    have h : |g x-g y| ≤ dist x y := by
      change |T⁻¹*f x-T⁻¹*f y| ≤ dist x y
      rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht]
      exact hf.2 x y
    gcongr
  have H := precision (proj ι k l m) hn L R hL hR hu hd hb ha g hg hl
  unfold g at H
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht] at H
  exact H

def rate (p q : ℝ) := p+q+1
def cost (p q : ℝ) := 2 * rate p q + 1
def requested (d : ℕ) (p q : ℝ) := rate p q + (d:ℝ)*cost p q

theorem exponent {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (d : ℕ) :
    0 ≤ requested d p q ∧ 0 ≤ cost p q + 1 := by
  unfold requested cost rate
  constructor <;> positivity

theorem plan (d : ℕ) (M B : ℝ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∀ᶠ t : ℕ in atTop, ∃ (n : ℕ) (U : ℝ),
      n ≠ 0 ∧ 1 ≤ U ∧ (d:ℝ)*U^2 ≤ (n:ℝ) ∧
      M*n ≤ exp ((cost p q+1)*t) ∧
      exp (-(requested d p q)*t) ≤ 1/(U*((n:ℝ)+1)^d) ∧
      exp (q*t)*((2*B+2)/U) ≤ exp (-p*t) := by
  have het : Tendsto (fun t : ℕ => exp t) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [het.eventually (eventually_ge_atTop ((d:ℝ)+3)),
    het.eventually (eventually_ge_atTop M),het.eventually (eventually_ge_atTop (2*B+2))]
    with t hd hm hb
  let U := exp (rate p q*t)
  have hU : 1 ≤ U := one_le_exp (by unfold rate; positivity)
  have hpos : 0 < U := exp_pos _
  let n := ⌈(d:ℝ)*U^2⌉₊+1
  have H : (n:ℝ)+1 ≤ exp (cost p q*t) := by
    have heq : exp (cost p q*t) = exp t * U^2 := by
      unfold U cost
      rw [← Real.exp_nat_mul,← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [heq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (sq_nonneg U))
    dsimp only [n]
    push_cast
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (d:ℝ)*U^2 by positivity),
      one_le_pow₀ hU (n:=2)]
  refine ⟨n,U,Nat.succ_ne_zero _,hU,?_,?_,?_,?_⟩
  · exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  · rw [add_mul,one_mul,Real.exp_add,mul_comm (exp _)]
    exact mul_le_mul hm (by linarith only [H]) (Nat.cast_nonneg _) (exp_pos _).le
  · rw [neg_mul, exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    unfold requested
    rw [add_mul,mul_assoc (d:ℝ),Real.exp_add,Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H d) hpos.le
  · rw [← mul_div_assoc,div_le_iff₀ hpos]
    exact (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq (by
      unfold U rate
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring)

end JointPrecision
#print axioms JointPrecision.square
#print axioms JointPrecision.scaled
#print axioms JointPrecision.exponent
#print axioms JointPrecision.plan
