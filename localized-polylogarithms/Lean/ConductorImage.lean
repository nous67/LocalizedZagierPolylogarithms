import ExactLevel

/-!
# Exact conductor after multiplying a frequency

At level q, the annihilator of a modulo q is the integral ideal
r such that q = (q + (a)) r. Multiplication by a induces an injective
additive map from the quotient by r to the quotient by q. Pulling back
an exact additive character along this map gives an exact character.
-/

noncomputable section
open NumberField
namespace ConductorImage

variable {F : Type} [Field F] [NumberField F] {q r : Ideal (𝓞 F)}

omit [NumberField F] in
theorem mul_mem (a : 𝓞 F) (h : q = (q ⊔ Ideal.span {a}) * r) {x : 𝓞 F}
    (hx : x ∈ r) : a*x ∈ q := by
  have ha : a ∈ q ⊔ Ideal.span {a} :=
    (le_sup_right : Ideal.span {a} ≤ q ⊔ Ideal.span {a}) (Ideal.subset_span (by simp))
  exact (le_of_eq h.symm) (Ideal.mul_mem_mul ha hx)

theorem mul_mem_iff (a : 𝓞 F) (h : q = (q ⊔ Ideal.span {a}) * r) (hq : q ≠ ⊥)
    (x : 𝓞 F) : a*x ∈ q ↔ x ∈ r := by
  refine ⟨fun hx => ?_, mul_mem a h⟩
  have hg : 0 < q ⊔ Ideal.span {a} := lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hq) le_sup_left
  have he : (q ⊔ Ideal.span {a}) * Ideal.span {x} ≤ q := by
    rw [Ideal.sup_mul, Ideal.span_singleton_mul_span_singleton]
    exact sup_le Ideal.mul_le_right (q.span_singleton_le_iff_mem.mpr hx)
  exact r.span_singleton_le_iff_mem.mp
    ((mul_le_mul_iff_of_pos_left hg).mp (he.trans (le_of_eq h)))

/-- Pullback of an additive character along multiplication by a. -/
def descend (a : 𝓞 F) (h : q = (q ⊔ Ideal.span {a}) * r)
    (χ : AddChar (𝓞 F ⧸ q) ℂ) : AddChar (𝓞 F ⧸ r) ℂ :=
  χ.compAddMonoidHom (r.liftQ (q.mkQ.comp (LinearMap.mulLeft (𝓞 F) a)) (by
    intro x hx
    exact LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (mul_mem a h hx))
    )).toAddMonoidHom

omit [NumberField F] in
@[simp] theorem descend_apply (a : 𝓞 F) (h : q = (q ⊔ Ideal.span {a}) * r)
    (χ : AddChar (𝓞 F ⧸ q) ℂ) (x : 𝓞 F) :
    descend a h χ (Ideal.Quotient.mk r x) = χ (Ideal.Quotient.mk q (a*x)) := rfl

theorem exact_descend (a : 𝓞 F) (h : q = (q ⊔ Ideal.span {a}) * r) (hq : q ≠ ⊥)
    (χ : AddChar (𝓞 F ⧸ q) ℂ) (hχ : ExactLevel.Exact χ) :
    ExactLevel.Exact (descend a h χ) := by
  intro J hJ
  obtain ⟨u,hu,hu0⟩ := (Submodule.ne_bot_iff J).mp hJ
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
  have hx : Ideal.Quotient.mk q (a*x) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, mul_mem_iff a h hq]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mpr hu0
  obtain ⟨v,hv,hv1⟩ := hχ (Ideal.span {Ideal.Quotient.mk q (a*x)})
    (mt Ideal.span_singleton_eq_bot.mp hx)
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hv
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk r (x*z), ?_, ?_⟩
  · rw [map_mul]
    exact J.mul_mem_right _ hu
  · rw [descend_apply, ← mul_assoc, map_mul]
    exact hv1

/-- The colon ideal gives the canonical integral quotient q / gcd(q,(a)). -/
theorem factor (a : 𝓞 F) (hq : q ≠ ⊥) :
    q = (q ⊔ Ideal.span {a}) * q.colon (Ideal.span {a}) := by
  obtain ⟨r, h⟩ := Ideal.dvd_iff_le.mpr (le_sup_left : q ≤ q ⊔ Ideal.span {a})
  have he : q.colon (Ideal.span {a}) = r := by
    ext x
    rw [Ideal.mem_colon_singleton, mul_comm, mul_mem_iff a h hq]
  rw [he]
  exact h

theorem canonical (a : 𝓞 F) (hq : q ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ)
    (hχ : ExactLevel.Exact χ) :
    ∃ ψ : AddChar (𝓞 F ⧸ q.colon (Ideal.span {a})) ℂ, ExactLevel.Exact ψ ∧
      ∀ x : 𝓞 F, ψ (Ideal.Quotient.mk (q.colon (Ideal.span {a})) x) =
        χ (Ideal.Quotient.mk q (a*x)) :=
  ⟨descend a (factor a hq) χ, exact_descend a (factor a hq) hq χ hχ,
    descend_apply a (factor a hq) χ⟩

/-- The ideal criterion is equivalent to Mathlib's multiplicative shift criterion. -/
theorem exact_iff_primitive {R : Type*} [CommRing R] (χ : AddChar R ℂ) :
    ExactLevel.Exact χ ↔ χ.IsPrimitive := by
  constructor
  · intro h a ha
    obtain ⟨v,hv,hv1⟩ := h (Ideal.span {a}) (mt Ideal.span_singleton_eq_bot.mp ha)
    obtain ⟨x,rfl⟩ := Ideal.mem_span_singleton.mp hv
    exact AddChar.ne_one_iff.mpr ⟨x,hv1⟩
  · intro h J hJ
    obtain ⟨a,ha,ha0⟩ := (Submodule.ne_bot_iff J).mp hJ
    obtain ⟨x,hx⟩ := AddChar.ne_one_iff.mp (h ha0)
    exact ⟨a*x,J.mul_mem_right _ ha,hx⟩

/-- A multiplier kills the shifted character on every argument exactly
when it belongs to the new conductor. -/
theorem annihilator (a : 𝓞 F) (h : q = (q ⊔ Ideal.span {a}) * r) (hq : q ≠ ⊥)
    (χ : AddChar (𝓞 F ⧸ q) ℂ) (hχ : ExactLevel.Exact χ) (v : 𝓞 F) :
    (∀ x : 𝓞 F, χ (Ideal.Quotient.mk q (a*(v*x))) = 1) ↔ v ∈ r := by
  rw [← mul_mem_iff a h hq, ← Ideal.Quotient.eq_zero_iff_mem]
  simp_rw [← mul_assoc, map_mul]
  constructor
  · intro hx
    by_contra hv
    obtain ⟨u,hu⟩ := AddChar.ne_one_iff.mp ((exact_iff_primitive χ).mp hχ hv)
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact hu (hx x)
  · intro hv x
    rw [hv,zero_mul,AddChar.map_zero_eq_one]

end ConductorImage
#print axioms ConductorImage.mul_mem_iff
#print axioms ConductorImage.descend_apply
#print axioms ConductorImage.exact_descend
#print axioms ConductorImage.factor
#print axioms ConductorImage.canonical
#print axioms ConductorImage.exact_iff_primitive
#print axioms ConductorImage.annihilator
