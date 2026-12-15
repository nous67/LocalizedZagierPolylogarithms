import Mathlib

/-!
# Primitive characters and additive Fourier support over a finite ring

The Fourier transform here is unnormalised and uses the positive additive
character. The multiplicative character is extended by zero off the units,
as in Mathlib's `MulChar`.
-/

namespace WeightFive.PrimitiveBlock

open Finset
open scoped Classical ComplexConjugate

variable {R : Type*} [CommRing R]

/-- No reduction modulo a nonzero ideal makes the character descend. -/
def Primitive (χ : MulChar R ℂ) : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → ∃ u : Rˣ, (u : R) - 1 ∈ I ∧ χ u ≠ 1

variable [Fintype R] {χ : MulChar R ℂ} {ψ : AddChar R ℂ}

/-- The change of variables by a principal unit fixes the additive factor. -/
theorem gaussSum_eq_zero_of_ideal (hχ : Primitive χ) {I : Ideal R} (hI : I ≠ ⊥)
    (hψ : ∀ x ∈ I, ψ x = 1) : gaussSum χ ψ = 0 := by
  obtain ⟨u, hu, hne⟩ := hχ I hI
  have hs : ψ.mulShift u = ψ := by
    ext x
    rw [AddChar.mulShift_apply, show (u : R) * x = ((u : R) - 1) * x + x by ring,
      ψ.map_add_eq_mul, hψ _ (I.mul_mem_right x hu), one_mul]
  exact eq_zero_of_mul_eq_self_left hne (by simpa only [hs] using gaussSum_mulShift χ ψ u)

/-- The Fourier transform of a primitive character vanishes off the
primitive additive characters, even when the ring has zero divisors. -/
theorem gaussSum_eq_zero (hχ : Primitive χ) (hψ : ¬ψ.IsPrimitive) :
    gaussSum χ ψ = 0 := by
  simp only [AddChar.IsPrimitive, not_forall, not_ne_iff] at hψ
  obtain ⟨a, ha, he⟩ := hψ
  apply gaussSum_eq_zero_of_ideal hχ (I := Ideal.span {a}) (by simpa using ha)
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
  change ψ.mulShift a y = 1
  rw [he]
  rfl

/-- Nonunit frequencies vanish for any choice of base additive character. -/
theorem gaussSum_nonunit (hχ : Primitive χ) (ψ : AddChar R ℂ) {a : R}
    (ha : ¬ IsUnit a) : gaussSum χ (ψ.mulShift a) = 0 :=
  gaussSum_eq_zero hχ (ψ.not_isPrimitive_mulShift ha)

/-- Unnormalised additive Fourier transform. -/
noncomputable def fourier (b : R → ℂ) (ψ : AddChar R ℂ) : ℂ := ∑ x, b x * ψ x

/-- Parseval in bilinear form. The sum here is over the full additive dual. -/
theorem parseval (b g : R → ℂ) :
    ∑ ψ : AddChar R ℂ, fourier b ψ * conj (fourier g ψ) =
    (Fintype.card R : ℂ) * ∑ x, b x * conj (g x) := by
  simp only [fourier, map_sum, map_mul, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have h (y : R) :
      (∑ ψ : AddChar R ℂ, b x * ψ x * (conj (g y) * conj (ψ y))) =
        b x * conj (g y) * (if x = y then (Fintype.card R : ℂ) else 0) := by
    simp_rw [mul_mul_mul_comm (b x) _ (conj (g y)), ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  simp_rw [h]
  simp [mul_comm]

/-- Only additive frequencies of exact conductor contribute to a
multiplicative correlation. -/
theorem primitive_parseval (hχ : Primitive χ) (b : R → ℂ) :
    ∑ ψ : AddChar R ℂ with ψ.IsPrimitive, fourier b ψ * conj (gaussSum χ ψ) =
    (Fintype.card R : ℂ) * ∑ x, b x * conj (χ x) := by
  refine Eq.trans (sum_filter_of_ne ?_) (parseval b χ)
  intro ψ _ h
  by_contra hn
  simp [gaussSum_eq_zero hχ hn] at h

/-- Exact energy of the primitive Gauss sums, with the unit count retained. -/
theorem primitive_energy (hχ : Primitive χ) :
    ∑ ψ : AddChar R ℂ with ψ.IsPrimitive, ‖gaussSum χ ψ‖ ^ 2 =
    (Fintype.card R : ℝ) * Fintype.card Rˣ := by
  apply Complex.ofReal_injective
  have h : ∀ x, χ x * conj (χ x) = (1 : MulChar R ℂ) x := by
    intro x
    change χ x * star (χ x) = _
    rw [MulChar.star_apply', ← MulChar.mul_apply, mul_inv_cancel]
  have e := primitive_parseval hχ χ
  change (∑ ψ : AddChar R ℂ with ψ.IsPrimitive, gaussSum χ ψ * conj (gaussSum χ ψ)) = _ at e
  simp only [h, MulChar.sum_one_eq_card_units, Complex.mul_conj, Complex.normSq_eq_norm_sq] at e
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using e

/-- Orthogonality on the unit group, with both characters extended by zero. -/
theorem mulChar_orthogonality (χ η : MulChar R ℂ) :
    ∑ x, χ x * conj (η x) = if χ = η then (Fintype.card Rˣ : ℂ) else 0 := by
  have h (x : R) : χ x * conj (η x) = (χ * η⁻¹) x := by
    change χ x * star (η x) = _
    rw [MulChar.star_apply', MulChar.mul_apply]
  simp_rw [h]
  split_ifs with e
  · rw [e, mul_inv_cancel, MulChar.sum_one_eq_card_units]
  · exact MulChar.sum_eq_zero_of_ne_one (by rwa [Ne, mul_inv_eq_one])

/-- Parseval on the primitive additive frequencies preserves orthogonality
of the primitive multiplicative characters. -/
theorem primitive_orthogonality {η : MulChar R ℂ} (hη : Primitive η)
    (χ : MulChar R ℂ) :
    ∑ ψ : AddChar R ℂ with ψ.IsPrimitive, gaussSum χ ψ * conj (gaussSum η ψ) =
    if χ = η then (Fintype.card R : ℂ) * Fintype.card Rˣ else 0 := by
  refine (primitive_parseval hη χ).trans ?_
  rw [mulChar_orthogonality, mul_ite, mul_zero]

private theorem pairing_sum {I J : Type*} (s : Finset I) (t : Finset J)
    (c : I → ℂ) (g : I → J → ℂ) (f : J → ℂ) (k : ℝ)
    (h : ∀ i ∈ s, ∑ y ∈ t, f y * conj (g i y) = k * c i) :
    ∑ y ∈ t, f y * conj (∑ i ∈ s, c i * g i y) =
      ((k * ∑ i ∈ s, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [map_sum, map_mul, mul_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [mul_left_comm (f _) (conj (c i)), ← mul_sum]
  rw [h i hi, mul_left_comm, mul_comm (conj (c i)), Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The full Bessel bound. There is no loss depending on the number of
primitive multiplicative characters in the family. -/
theorem primitive_family_bessel (S : Finset (MulChar R ℂ)) (hS : ∀ χ ∈ S, Primitive χ)
    (b : R → ℂ) :
    (Fintype.card R : ℝ) * (∑ χ ∈ S, ‖∑ x, b x * conj (χ x)‖ ^ 2) ≤
      (Fintype.card Rˣ : ℝ) * ∑ ψ : AddChar R ℂ with ψ.IsPrimitive, ‖fourier b ψ‖ ^ 2 := by
  let T := univ.filter (fun ψ : AddChar R ℂ => ψ.IsPrimitive)
  let c := fun χ : MulChar R ℂ => ∑ x, b x * conj (χ x)
  let P := fun ψ : AddChar R ℂ => ∑ χ ∈ S, c χ * gaussSum χ ψ
  let E := ∑ χ ∈ S, ‖c χ‖ ^ 2
  let N : ℝ := Fintype.card R
  let U : ℝ := Fintype.card Rˣ
  have hP : ∀ η ∈ S, ∑ ψ ∈ T, P ψ * conj (gaussSum η ψ) = ((N * U : ℝ) : ℂ) * c η := by
    intro η hη
    simp only [P, sum_mul, mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum, show ∀ χ, ∑ ψ ∈ T, gaussSum χ ψ * conj (gaussSum η ψ) =
      if χ = η then (Fintype.card R : ℂ) * Fintype.card Rˣ else 0 from
      primitive_orthogonality (hS η hη)]
    simp [hη, N, U, mul_comm]
  have hE : ∑ ψ ∈ T, ‖P ψ‖ ^ 2 = N * U * E := by
    apply Complex.ofReal_injective
    have h := pairing_sum S T c gaussSum P (N * U) hP
    change (∑ ψ ∈ T, P ψ * conj (P ψ)) = _ at h
    simpa only [Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq] using h
  have hB : ∑ ψ ∈ T, fourier b ψ * conj (P ψ) = ((N * E : ℝ) : ℂ) := by
    apply pairing_sum S T c gaussSum (fourier b) N
    intro χ hχ
    simpa only [N, Complex.ofReal_natCast] using primitive_parseval (hS χ hχ) b
  have hne : 0 ≤ N * E := by unfold N E; positivity
  rcases hne.eq_or_lt with hzero | hpos
  · change N * E ≤ _
    rw [← hzero]
    positivity
  apply le_of_mul_le_mul_left _ hpos
  change N * E * (N * E) ≤ N * E * (U * ∑ ψ ∈ T, ‖fourier b ψ‖ ^ 2)
  have hbn := congrArg norm hB
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hne] at hbn
  rw [← sq]
  conv_lhs => rw [← hbn]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, RCLike.norm_conj]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun ψ => ‖fourier b ψ‖) (fun ψ => ‖P ψ‖)).trans ?_
  rw [hE]
  exact le_of_eq (by ring)

/-- Cauchy–Schwarz after discarding the imprimitive frequencies. -/
theorem primitive_bessel (hχ : Primitive χ) (b : R → ℂ) :
    (Fintype.card R : ℝ) * ‖∑ x, b x * conj (χ x)‖ ^ 2 ≤
      (Fintype.card Rˣ : ℝ) * ∑ ψ : AddChar R ℂ with ψ.IsPrimitive, ‖fourier b ψ‖ ^ 2 := by
  simpa using primitive_family_bessel {χ} (by simpa using hχ) b

/-- The usual twist formula extends to nonunits because both sides vanish. -/
theorem gaussSum_twist (hχ : Primitive χ) (ψ : AddChar R ℂ) (a : R) :
    gaussSum χ (ψ.mulShift a) = conj (χ a) * gaussSum χ ψ := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    change _ = star (χ u) * _
    rw [MulChar.star_apply', ← gaussSum_mulShift χ ψ u, ← mul_assoc,
      ← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe, one_mul]
  · rw [gaussSum_nonunit hχ ψ ha, χ.map_nonunit ha, map_zero, zero_mul]

/-- Fourier inversion at 1 computes the squared norm at every primitive
additive character. The proof requires no field hypothesis on the source. -/
theorem gaussSum_norm_sq (hχ : Primitive χ) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = (Fintype.card R : ℝ) := by
  have hb : Function.Bijective ψ.mulShift :=
    (Fintype.bijective_iff_injective_and_card ψ.mulShift).2
      ⟨AddChar.to_mulShift_inj_of_isPrimitive hψ, AddChar.card_eq.symm⟩
  have h := parseval χ (fun x => if x = 1 then 1 else 0)
  simp only [fourier, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
    apply_ite (⇑(starRingEnd ℂ)), map_one, map_zero, mul_ite, mul_one, mul_zero] at h
  have hi : ∑ η : AddChar R ℂ, gaussSum χ η * conj (η 1) = (Fintype.card R : ℂ) := h
  rw [← hb.sum_comp (fun η => gaussSum χ η * conj (η 1))] at hi
  simp only [gaussSum_twist hχ, AddChar.mulShift_apply, mul_one] at hi
  have he : gaussSum χ ψ * conj (gaussSum χ ψ) = (Fintype.card R : ℂ) := by
    refine Eq.trans ?_ hi
    conv_lhs => rhs; rw [gaussSum, map_sum]
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by rw [map_mul, mul_left_comm, ← mul_assoc]
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
  exact_mod_cast he

/-- Existence of a primitive multiplicative character forces existence of
a primitive additive character. -/
theorem exists_primitive_addChar (hχ : Primitive χ) :
    ∃ ψ : AddChar R ℂ, ψ.IsPrimitive := by
  by_contra! h
  have e := primitive_energy hχ
  have he : (univ.filter fun ψ : AddChar R ℂ => ψ.IsPrimitive) = ∅ := by
    ext ψ
    simp [h ψ]
  rw [he, sum_empty] at e
  exact (by positivity : (0 : ℝ) < Fintype.card R * (Fintype.card Rˣ : ℝ)).ne e

end WeightFive.PrimitiveBlock
