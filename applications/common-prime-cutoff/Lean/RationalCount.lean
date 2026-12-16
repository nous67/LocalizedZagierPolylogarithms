import RationalEuler

/-! Common Prime Cutoff (23) in integral coordinates. The third
coefficient is negated to put it on the right of the equation. -/
noncomputable section
open NumberField IsDedekindDomain SingularProduct ArithmeticLocalization
open ArithmeticLocalization.Condition WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2000000
namespace CommonPrimeCutoff.Count

open Filter Finset BernsteinCount
variable {Z : Type*} [TopologicalSpace Z]
abbrev toInt := Rat.ringOfIntegersEquiv

def expectation (p : Data ℚ Z) (f : C(Z,ℝ)) : ℝ :=
  (∑ i ∈ p.x.event, ∑ j ∈ p.y.event, ∑ k ∈ p.z.event,
    if toInt p.d.a * toInt (p.x.full i) + toInt p.d.b * toInt (p.y.full j) =
        -toInt p.d.c * toInt (p.z.full k)
    then p.x.prob i * p.y.prob j * p.z.prob k * f (p.point i j k) else 0) / p.eventMass

theorem normalization (p : Data ℚ Z) (f : C(Z,ℝ)) :
    p.count f = p.a.Y * expectation p f := by
  have he (i j k) : p.solves i j k ↔
      toInt p.d.a * toInt (p.x.full i) + toInt p.d.b * toInt (p.y.full j) =
        -toInt p.d.c * toInt (p.z.full k) := by
    rw [Data.solves, ← toInt.injective.eq_iff, map_add, map_add, map_mul, map_mul,
      map_mul, map_zero, neg_mul, eq_neg_iff_add_eq_zero]
  simp only [Data.count, LinearMap.coe_mk, AddHom.coe_mk, Data.scale, dimension,
    pow_one, expectation, he]

def product (d : MainData.Coeff ℚ) := toInt d.a * toInt d.b * (-toInt d.c)

theorem sign (d : MainData.Coeff ℚ) : series (abc d) = series (product d) := by
  have h : product d = -abc d := by simp [product, abc, toInt]
  rw [h]
  simp only [series, dvd_neg]

/-- Uniform in all the data at the same X, from the same analytic inputs
as the number-field theorem. -/
theorem common [CompactSpace Z] {ι : Type*} {X : ι → ℝ} {p : ι → Data ℚ Z}
    {I : ι → C(Z,ℝ) →ₗ[ℝ] ℝ} (S : Submonoid C(Z,ℝ))
    (sep : (Algebra.adjoin ℝ (S : Set C(Z,ℝ))).SeparatesPoints)
    (inputs : ∀ f ∈ S, Nonempty (Input X p I f))
    (hp : ∀ᶠ i in comap X atTop, Positive (I i)) {K : ℝ} (hk : 0 ≤ K)
    (hm : ∀ᶠ i in comap X atTop, I i 1 ≤ K)
    (f : C(Z,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ i, X i = x →
      |(p i).a.Y * expectation (p i) f - series (product (p i).d) * I i f| < ε := by
  simpa only [normalization, rational_series, sign] using conditional S sep inputs hp hk hm f he

end CommonPrimeCutoff.Count
#print axioms CommonPrimeCutoff.Count.common
