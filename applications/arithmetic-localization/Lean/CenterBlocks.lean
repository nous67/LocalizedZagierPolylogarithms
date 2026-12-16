import ExactFrequencies
import MainData

/-! Evaluate the finite center sum from primitive multiplicative moments.
The three finite spaces may have different cardinalities. In applications
a draw is a product of the free factors and w includes its probability. -/
noncomputable section
open Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

namespace ArithmeticLocalization.Frequency
variable {F : Type} [Field F] [NumberField F]
    {I q : Ideal (𝓞 F)} {V : Finset (Ideal (𝓞 F))}

structure Draw (F : Type) [Field F] where
  ι : Type
  [size : Fintype ι]
  m : ι → 𝓞 F
  w : ι → ℂ

attribute [instance] Draw.size

def Draw.mass (x : Draw F) := ∑ i, x.w i

def Draw.wave (x : Draw F) (a : 𝓞 F) (χ : AddChar (𝓞 F ⧸ q) ℂ) :=
  ∑ i, x.w i * χ (Ideal.Quotient.mk q (a * x.m i))

def raw (V : Finset (Ideal (𝓞 F))) (d : MainData.Coeff F) (x y z : Draw F) :=
  ∑ q ∈ V, ∑ χ ∈ ArcCompare.exactSet q, x.wave d.a χ * y.wave d.b χ * z.wave d.c χ

structure Moments (P : Ideal (𝓞 F) → Prop) (x : Draw F) (M E : ℝ) : Prop where
  main : ‖x.mass‖ ≤ M
  other : ∀ A : Finset (Units.Mode (𝓞 F)), (∀ ξ ∈ A, Units.Good P ξ) →
    (∑ ξ ∈ A, ‖Units.primitiveMoment x.m x.w ξ‖) ≤ E

def Draw.free (x : Draw F) (I : Ideal (𝓞 F)) :=
  ∀ i, IsUnit (Ideal.Quotient.mk I (x.m i))

def signal (x : Draw F) (hx : x.free I) :=
  Units.sample (fun i => (hx i).unit) x.w

omit [NumberField F] in
theorem signal_eq (x : Draw F) (hx : x.free I) (h : I ≤ q) (a : 𝓞 F)
    (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    signal x hx ((lift I χ).mulShift (Ideal.Quotient.mk I a)) = x.wave a χ := by
  unfold signal Units.sample Draw.wave
  exact sum_congr rfl fun i _ => by
    rw [AddChar.mulShift_apply, IsUnit.unit_spec, ← map_mul, apply_lift h,
      Ideal.Quotient.factor_mk]

theorem raw_eq (h : ∀ q ∈ V, I ≤ q) (hv : ∀ q ∈ V, q ≠ ⊥)
    (d : MainData.Coeff F) {x y z : Draw F} (hx : x.free I) (hy : y.free I) (hz : z.free I) :
    let κ := Ideal.Quotient.mk I
    raw V d x y z = triple (centers I V) (κ d.a) (κ d.b) (κ d.c)
      (signal x hx) (signal y hy) (signal z hz) := by
  dsimp only
  rw [raw, triple, centers, sum_biUnion (disjoint h hv)]
  refine sum_congr rfl fun q hq => ?_
  rw [level, sum_image (lift_injective (h q hq)).injOn]
  exact sum_congr rfl fun χ _ => by simp only [signal_eq _ _ (h q hq)]

theorem main_eq [Fintype (𝓞 F ⧸ I)] (h : ∀ q ∈ V, I ≤ q) (hv : ∀ q ∈ V, q ≠ ⊥)
    (d : MainData.Coeff F) (x y z : Draw F) :
    let κ := Ideal.Quotient.mk I
    triple (centers I V) (κ d.a) (κ d.b) (κ d.c)
        (Units.main x.w) (Units.main y.w) (Units.main z.w) =
      (∑ q ∈ V, LocalEuler.idealTerm F q d.a d.b d.c) * (x.mass * y.mass * z.mass) := by
  dsimp only
  rw [← euler h hv, triple, triple, sum_mul]
  refine sum_congr rfl fun θ _ => ?_
  unfold Units.main Draw.mass
  ring

variable [Fintype (𝓞 F ⧸ I)] {P : Ideal (𝓞 F) → Prop} {K M E : ℝ}

theorem image_estimate (h : ∀ q ∈ V, I ≤ q) (hp : ∀ q ∈ V, ∀ f, q ≤ f → P f)
    (hk : Units.ratio (𝓞 F ⧸ I) ≤ K^2)
    (a : 𝓞 F) {x : Draw F} (hx : x.free I) (mx : Moments P x M E) :
    input (centers I V) (Ideal.Quotient.mk I a) (signal x hx) (Units.main x.w)
      (K*M) (K*E) := by
  constructor
  · refine (Units.principal_energy x.w _).trans ?_
    rw [mul_pow]
    exact mul_le_mul hk (pow_le_pow_left₀ (norm_nonneg _) mx.main 2) (sq_nonneg _) (sq_nonneg _)
  · refine (Units.by_conductor x.m x.w (fun i => (hx i).unit)
      (fun i => (hx i).unit_spec) (detected h hp a) mx.other).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

theorem finite (h : ∀ q ∈ V, I ≤ q) (hv : ∀ q ∈ V, q ≠ ⊥)
    (hp : ∀ q ∈ V, ∀ f, q ≤ f → P f)
    (hk : Units.ratio (𝓞 F ⧸ I) ≤ K^2) (hk₀ : 0 ≤ K) (he : 0 ≤ E) (hm : E ≤ M)
    (d : MainData.Coeff F) {x y z : Draw F} (hx : x.free I) (hy : y.free I) (hz : z.free I)
    (mx : Moments P x M E) (my : Moments P y M E) (mz : Moments P z M E) :
    ‖raw V d x y z - (∑ q ∈ V, LocalEuler.idealTerm F q d.a d.b d.c) *
      (x.mass * y.mass * z.mass)‖ ≤ 7 * (K*M)^2 * (K*E) := by
  rw [raw_eq h hv d hx hy hz, ← main_eq h hv d x y z]
  let κ := Ideal.Quotient.mk I
  exact replace (d.ab.map κ) (d.ac.map κ) (d.bc.map κ)
    (mul_nonneg hk₀ he) (mul_le_mul_of_nonneg_left hm hk₀)
    (image_estimate h hp hk d.a hx mx) (image_estimate h hp hk d.b hy my)
    (image_estimate h hp hk d.c hz mz)

end ArithmeticLocalization.Frequency
#print axioms ArithmeticLocalization.Frequency.finite
