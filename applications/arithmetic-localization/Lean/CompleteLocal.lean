import PoleMean

/-! Complete means in §4, residual exponent d + m ≥ 2. Take
m = floor((d + m)/2), or use any smaller positive m. The constants
require separation only from the distinguished pole at zero. -/
noncomputable section
open NumberField IsDedekindDomain Finset Ring
open scoped Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000
namespace ArithmeticLocalization.PrimePower
open Band
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    {ι : Type*} [Fintype ι] {d m t a b D : ℕ}
    [Fintype (residue v (d+m))] [Fintype (residue v m)]

/-- The additive residual phase, including coefficients divisible by
the residue characteristic. The budget controls the order of t cᵢ. -/
theorem complete_additive (hm : 0 < m) (hl : m ≤ d) (hd : 0 < D)
    {s c : ι → 𝓞 F} {i : ι} (hi : s i = 0)
    (hw : -(t:𝓞 F) * c i ∉ v.asIdeal^(a+1))
    (hs : ∀ j, j ≠ i → s j ∉ v.asIdeal^(b+1))
    (budget : a + (Fintype.card ι - 1)*((t+1)*b) < (m+1)/2)
    (degree : (t+1)*(Fintype.card ι - 1) ≤ D)
    (ψ : AddChar (residue v (d+m)) ℂ) (hp : ψ.IsPrimitive) :
    ‖∑ x, wave (fun j => Ideal.Quotient.mk _ (s j))
      (fun j y => ψ (Ideal.Quotient.mk _ (c j) * inverse y^t)) x‖ /
      (Ideal.absNorm v.asIdeal : ℝ)^(d+m) ≤ D / (Ideal.absNorm v.asIdeal : ℝ)^(m ⌈/⌉ (2*D)) := by
  obtain ⟨B⟩ := exists_band v hl
  refine poles v (w := fun j => -(t:𝓞 F) * c j) hm hd hi hw hs budget degree
    (fun j y => ψ (Ideal.Quotient.mk _ (c j) * inverse y^t))
    (fun _ _ => (ψ.norm_apply _).le) B (B.additive ψ) (B.primitive_add hp) ?_
  intro j x hx h
  have he := B.additive_pole ψ (Ideal.Quotient.mk _ (c j)) t hx h
  simpa only [map_mul, map_neg, map_natCast, Ideal.Quotient.factor_mk] using he

/-- The signed product in (21). The numerator of its logarithmic
derivative at the distinguished pole has coefficient ±1. -/
theorem complete_multiplicative (hm : 0 < m) (hl : m ≤ d) (hd : 0 < D)
    {s : ι → 𝓞 F} {i : ι} (hi : s i = 0) (neg : ι → Bool)
    (hs : ∀ j, j ≠ i → s j ∉ v.asIdeal^(b+1))
    (budget : (Fintype.card ι - 1)*b < (m+1)/2)
    (degree : Fintype.card ι - 1 ≤ D)
    (χ : MulChar (residue v (d+m)) ℂ) (hp : WeightFive.PrimitiveBlock.Primitive χ) :
    ‖∑ x, wave (fun j => Ideal.Quotient.mk _ (s j))
      (fun j y => χ (signed (neg j) y)) x‖ /
      (Ideal.absNorm v.asIdeal : ℝ)^(d+m) ≤ D / (Ideal.absNorm v.asIdeal : ℝ)^(m ⌈/⌉ (2*D)) := by
  obtain ⟨B⟩ := exists_band v hl
  have hw : sign (neg i) ∉ v.asIdeal^(0+1) := by
    have h₁ := (Ideal.ne_top_iff_one v.asIdeal).mp v.isPrime.ne_top
    cases neg i <;> simpa [sign] using h₁
  refine poles v (t := 0) (w := fun j => sign (neg j)) hm hd hi hw hs
    (by simpa using budget) (by simpa using degree)
    (fun j y => χ (signed (neg j) y)) (fun _ _ => PrimitiveOrthogonality.norm_le_one χ _)
    B (B.multiplicative χ) (B.primitive_mul hp) ?_
  intro j x hx h
  have he := B.multiplicative_pole χ (neg j) hx h
  cases hneg : neg j <;> simpa [sign,hneg] using he

end ArithmeticLocalization.PrimePower
#print axioms ArithmeticLocalization.PrimePower.complete_additive
#print axioms ArithmeticLocalization.PrimePower.complete_multiplicative
