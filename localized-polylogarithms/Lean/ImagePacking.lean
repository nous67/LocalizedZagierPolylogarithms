import TraceSeparation
import ProductPacking

/-!
# Counting lifted image centers with a common conductor divisor

The common divisor J improves the squared conductor scale by N(J).
The points in the finite set are lifts in F. Distinct lifts of the
same torus point are allowed and counted separately.
-/
noncomputable section
open NumberField Finset TorusExact
open scoped Classical
namespace ImagePacking

variable (F : Type) [Field F] [NumberField F]

def constant : ℝ := 8^Module.finrank ℚ F / TraceSeparation.constant F

theorem positive : 0 < constant F :=
  div_pos (pow_pos (by norm_num) _) (TraceSeparation.positive F)

theorem nonneg : 0 ≤ constant F := (positive F).le

variable {J : Ideal (𝓞 F)} {T : ℝ}

/-- A common divisor gives a uniform lower bound for every pair. -/
theorem separation (hJ : J ≠ ⊥) (hT : 0 < T) {x y : F}
    (hx : conductor (TraceCenter.center F x) ≤ J)
    (hy : conductor (TraceCenter.center F y) ≤ J)
    (hX : (Ideal.absNorm (conductor (TraceCenter.center F x)) : ℝ) ≤ T)
    (hY : (Ideal.absNorm (conductor (TraceCenter.center F y)) : ℝ) ≤ T)
    (hne : x ≠ y) :
    TraceSeparation.constant F * (Ideal.absNorm J : ℝ) / T^2 ≤
      ∏ v : InfinitePlace F, ‖v.embedding x - v.embedding y‖^v.mult := by
  let I := conductor (TraceCenter.center F x)
  let K := conductor (TraceCenter.center F y)
  have h₁ : I ≠ ⊥ := TraceCenter.nonzero F x
  have h₂ : K ≠ ⊥ := TraceCenter.nonzero F y
  have h₃ : I ⊔ K ≠ ⊥ := ne_bot_of_le_ne_bot h₁ le_sup_left
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h₃)
  have hj : 0 < (Ideal.absNorm J : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ))
  have hle : (Ideal.absNorm J : ℝ) ≤ Ideal.absNorm (I ⊔ K) :=
    Nat.cast_le.mpr (Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le (sup_le hx hy)))
  have hratio : (Ideal.absNorm I : ℝ) * Ideal.absNorm K / Ideal.absNorm (I ⊔ K) ≤
      T^2 / (Ideal.absNorm J : ℝ) := by
    rw [sq]
    exact div_le_div₀ (mul_nonneg hT.le hT.le)
      (mul_le_mul hX hY (Nat.cast_nonneg _) hT.le) hj hle
  have h := (TraceSeparation.ratio F h₁ h₂ (θ := x) (θ' := y) le_rfl le_rfl hne).trans
    (mul_le_mul_of_nonneg_left hratio (prod_nonneg fun _ _ => by positivity))
  rw [← mul_div_assoc, le_div_iff₀ hj] at h
  exact (div_le_iff₀ (sq_pos_of_pos hT)).mpr h

theorem bound (s : Finset F) (hJ : J ≠ ⊥)
    (hdiv : ∀ z ∈ s, conductor (TraceCenter.center F z) ≤ J) (hT : 0 < T)
    (hsize : ∀ z ∈ s, (Ideal.absNorm (conductor (TraceCenter.center F z)) : ℝ) ≤ T)
    (c : InfinitePlace F → ℂ) (R : InfinitePlace F → ℝ) (hR : ∀ v, 0 ≤ R v)
    (hb : ∀ z ∈ s, ∀ v : InfinitePlace F, ‖v.embedding z - c v‖ ≤ R v) :
    (s.card : ℝ) ≤ 1 + constant F * (∏ v, R v ^ v.mult) * T^2 / (Ideal.absNorm J : ℝ) := by
  have hj : 0 < (Ideal.absNorm J : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ))
  have hδ := div_pos (mul_pos (TraceSeparation.positive F) hj) (sq_pos_of_pos hT)
  refine (ProductPacking.bound s hδ (fun x hx y hy =>
    separation F hJ hT (hdiv x hx) (hdiv y hy) (hsize x hx) (hsize y hy)) c R hR hb).trans_eq ?_
  unfold constant
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end ImagePacking
#print axioms ImagePacking.positive
#print axioms ImagePacking.nonneg
#print axioms ImagePacking.separation
#print axioms ImagePacking.bound
