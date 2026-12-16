import CriticalPolynomial

/-! Complete mean after first-order expansion at a prime power.
Primitivity forces the cleared polynomial condition on each surviving
class. This works for both types of residual character in §4. -/
noncomputable section
open NumberField Polynomial IsDedekindDomain Finset
open scoped Classical
set_option maxHeartbeats 2600000
namespace ArithmeticLocalization.PrimePower
variable {ι : Type*} [Fintype ι]

theorem clear {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S)
    (s w : ι → R) (t : ℕ) (x : R) (z : ι → S)
    (hz : ∀ i, z i * π (x + s i) = 1) :
    π ((numerator s w t).eval x) =
      (∑ i, π (w i) * z i^(t+1)) * ∏ j, π (x + s j)^(t+1) := by
  rw [evaluation, map_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_prod, ← mul_prod_erase univ _ (mem_univ i)]
  simp only [map_pow]
  rw [mul_assoc, ← mul_assoc (z i ^ (t + 1)), ← mul_pow, hz, one_pow, one_mul]

variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

/-- The weights w include the numerator of the derivative. When a
denominator is not a unit the shift law must keep the value zero. -/
theorem stationary {r m D a b t : ℕ} (hm : 0 < m) (hr : m ≤ r) (hd : 0 < D)
    {s w : ι → 𝓞 F} {i : ι} (hi : s i = 0)
    (hw : w i ∉ v.asIdeal^(a+1))
    (hs : ∀ j, j ≠ i → s j ∉ v.asIdeal^(b+1))
    (budget : a + (Fintype.card ι - 1)*((t+1)*b) < (m+1)/2)
    (degree : (t+1)*(Fintype.card ι - 1) ≤ D)
    [Fintype (𝓞 F ⧸ (v.asIdeal^r))] [Fintype (𝓞 F ⧸ (v.asIdeal^m))]
    (V : (𝓞 F ⧸ (v.asIdeal^r)) → ℂ) (hV : ∀ x, ‖V x‖ ≤ 1)
    (ψ : AddChar (𝓞 F ⧸ (v.asIdeal^m)) ℂ) (hp : ψ.IsPrimitive)
    (u : (𝓞 F ⧸ (v.asIdeal^m)) → (𝓞 F ⧸ (v.asIdeal^r)))
    (z : (𝓞 F ⧸ (v.asIdeal^r)) → ι → (𝓞 F ⧸ (v.asIdeal^m)))
    (units : ∀ y, V (Ideal.Quotient.mk _ y) ≠ 0 → ∀ j,
      z (Ideal.Quotient.mk _ y) j * Ideal.Quotient.mk _ (y + s j) = 1)
    (shift : ∀ x h, V (x + u h) = V x *
      ψ ((∑ j, Ideal.Quotient.mk _ (w j) * z x j^(t+1)) * h)) :
    ‖∑ x, V x‖ / (Ideal.absNorm v.asIdeal : ℝ)^r ≤
      D / (Ideal.absNorm v.asIdeal : ℝ)^(m ⌈/⌉ (2*D)) := by
  let π := Ideal.Quotient.mk (v.asIdeal^m)
  let c := fun x => ∑ j, π (w j) * z x j^(t+1)
  apply mean v hm hr hd (numerator s w t) ((degree_bound _ _ _).trans degree)
    (separated v hi hw hs budget) V hV (fun x => ψ.mulShift (c x)) u shift
  intro x hx hv
  have hc : c x = 0 := Classical.byContradiction fun h => hp h hx
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨y,rfl,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [clear π s w t y _ (units y hv)]
  exact (congrArg (fun z => z * ∏ j, π (y + s j)^(t+1)) hc).trans (zero_mul _)

end ArithmeticLocalization.PrimePower
#print axioms ArithmeticLocalization.PrimePower.stationary
