import SignedCount
import ArcAssembly

/-! Global Parseval with collisions, and a local Cauchy–Schwarz estimate
on an arbitrary measurable part of the torus. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

open WeightFive.FourierCount TorusCharacter TorusSum MeasureTheory Filter Topology


open Real ArcAssembly

namespace Trial
variable (p : Trial F)

/-- Total absolute mass and the largest fiber mass. Repeated products
are allowed, including products differing only by unit assignments. -/
def Atom (x : Draw F) (A : ℝ) : Prop :=
  (∑ i, ‖x.w i‖) ≤ 1 ∧ ∀ i, (∑ j with x.m i = x.m j, ‖x.w j‖) ≤ A

theorem parseval {x : Draw F} {A : ℝ} (ha : 0 ≤ A) (h : Atom x A)
    {a : 𝓞 F} (hne : a ≠ 0) :
    (∫ t, ‖x.poly a t‖^2 ∂prob (Axis F)) ≤ A := by
  let B := ∫ t, ‖x.poly a t‖^2 ∂prob (Axis F)
  have hb : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  change B ≤ A
  rw [show B = ‖(B : ℂ)‖ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]]
  unfold B Draw.poly
  rw [collisions _ (coords_injective F)]
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ i, ‖x.w i‖ * A) (sum_le_sum ?_) ?_
  · intro i _
    simp only [mul_right_inj' hne]
    rw [← sum_filter]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, RCLike.norm_conj, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2 i) (norm_nonneg _)
  · rw [← sum_mul]
    exact mul_le_of_le_one_left ha h.1

def first := p.x.poly p.e.a
def second := p.y.poly p.e.b
def third := p.z.poly p.e.c

def area (f : Torus F → ℂ) (S : Set (Torus F)) :=
  p.weight * ∫ t in S, ‖f t‖^2 ∂prob (Axis F)

theorem positive (h : p.a.Regular) : 0 < p.weight :=
  pow_pos h.pos _

theorem member (x : Draw F) (a : 𝓞 F) :
    MemLp (x.poly a) 2 (prob (Axis F)) :=
  (continuous_poly _ _ _).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem global {x : Draw F} {a : 𝓞 F} (hne : a ≠ 0) (h : p.a.Regular)
    {C : ℝ} (hc : 0 ≤ C) (hx : Atom x (C / p.weight)) (S : Set (Torus F)) :
    p.area (x.poly a) S ≤ C := by
  have hp := p.positive h
  apply (le_div_iff₀' hp).mp
  refine le_trans ?_ (parseval (div_nonneg hc hp.le) hx hne)
  apply setIntegral_le_integral _ (Eventually.of_forall fun _ => sq_nonneg _)
  exact (member x a).integrable_norm_pow (by norm_num)

theorem local_bound (h : p.a.Regular) {S : Set (Torus F)} {A G H : ℝ}
    (ha : 0 ≤ A) (hg : 0 ≤ G)
    (hs : ∀ᵐ t ∂(prob (Axis F)).restrict S, ‖p.first t‖^2 ≤ A)
    (hG : p.area p.second S ≤ G) (hH : p.area p.third S ≤ H) :
    p.weight * (∫ t in S, ‖p.integrand t‖ ∂prob (Axis F)) ≤ √(A * G * H) := by
  have hp := p.positive h
  let μ := (prob (Axis F)).restrict S
  let J := ∫ t, ‖p.second t‖^2 ∂μ
  let K := ∫ t, ‖p.third t‖^2 ∂μ
  have hj : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hk : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
  have hm : ∀ᵐ t ∂μ.restrict Set.univ, ‖p.first t‖ ≤ √A := by
    rw [Measure.restrict_univ]
    exact hs.mono fun _ ht => Real.le_sqrt_of_sq_le ht
  have hb : (∫ t, ‖p.integrand t‖ ∂μ) ≤ √A * (√J * √K) := by
    have hz := ArcAssembly.small_integral ((member p.y p.e.b).restrict S)
      ((member p.z p.e.c).restrict S) (Real.sqrt_nonneg _) hm
    rw [setIntegral_univ] at hz
    exact hz
  refine (mul_le_mul_of_nonneg_left hb hp.le).trans (Real.le_sqrt_of_sq_le ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hj, Real.sq_sqrt hk]
  calc
    _ = A * (p.weight * J) * (p.weight * K) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hG ha) hH
      (mul_nonneg hp.le hk) (mul_nonneg ha hg)

end Trial
end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.Trial.parseval
#print axioms ArithmeticLocalization.Frequency.Trial.local_bound
