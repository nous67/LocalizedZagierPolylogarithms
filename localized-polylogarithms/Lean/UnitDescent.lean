import ConductorImage
import PrimitiveOrthogonality
import LocalEuler

/-!
# The main term after reduction of a conductor

Surjective reduction of unit groups preserves normalized averages. This
identifies each descended main term with a sum at the original modulus,
so the three original coefficients enter a single exact Euler block.
-/
noncomputable section
open NumberField Finset
open scoped Classical

namespace UnitDescent

/-- Translation invariance, applied in each order to the same double sum. -/
theorem pullback {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (π : G →* H) (hπ : Function.Surjective π) (f : H → ℂ) :
    (∑ y : H, f y) / (Fintype.card H : ℂ) =
    (∑ x : G, f (π x)) / (Fintype.card G : ℂ) := by
  have ht (x : G) : (∑ y : H, f (y * π x)) = ∑ y : H, f y :=
    Equiv.sum_comp (Equiv.mulRight (π x)) f
  have hs (y : H) : (∑ x : G, f (y * π x)) = ∑ x : G, f (π x) := by
    obtain ⟨z,rfl⟩ := hπ y
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft z) (fun x => f (π x))
  rw [div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero)]
  calc
    _ = ∑ x : G, ∑ y : H, f (y * π x) := by
      simp only [ht, sum_const, card_univ, nsmul_eq_mul, mul_comm]
    _ = ∑ y : H, ∑ x : G, f (y * π x) := sum_comm
    _ = _ := by simp only [hs, sum_const, card_univ, nsmul_eq_mul, mul_comm]

variable {F : Type} [Field F] {q r : Ideal (𝓞 F)}

/-- The normalized unit sum before reduction of the modulus. -/
def average (q : Ideal (𝓞 F)) [Fintype (𝓞 F ⧸ q)] (a : 𝓞 F)
    (χ : AddChar (𝓞 F ⧸ q) ℂ) :=
  (∑ u : (𝓞 F ⧸ q)ˣ, χ (Ideal.Quotient.mk q a * u.val)) /
    (Fintype.card (𝓞 F ⧸ q)ˣ : ℂ)

/-- A coefficient can be absorbed in the conductor. This equality holds
even if the additive character initially has smaller conductor. -/
theorem eq [Fintype (𝓞 F ⧸ q)] [Fintype (𝓞 F ⧸ r)] (a : 𝓞 F)
    (h : q = (q ⊔ Ideal.span {a}) * r) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    ResidueEnergy.unitAverage (ConductorImage.descend a h χ) = average q a χ := by
  have hqr : q ≤ r := (le_of_eq h).trans Ideal.mul_le_left
  let π := Units.map (Ideal.Quotient.factor hqr).toMonoidHom
  have he (x : 𝓞 F ⧸ q) : ConductorImage.descend a h χ (Ideal.Quotient.factor hqr x) =
      χ (Ideal.Quotient.mk q a * x) := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, ConductorImage.descend_apply, map_mul]
  unfold ResidueEnergy.unitAverage average
  rw [pullback π (PrimitiveOrthogonality.reduce_surjective hqr)]
  exact congrArg (· / (Fintype.card (𝓞 F ⧸ q)ˣ : ℂ))
    (sum_congr rfl fun x _ => he x.val)

private theorem indicator {R : Type*} [CommRing R] [Fintype R] (f : R → ℂ) :
    (∑ u : Rˣ, f u.val) = ∑ x : R, if IsUnit x then f x else 0 := by
  rw [← sum_filter]
  refine sum_bij (fun u _ => (u : R)) (fun u _ => mem_filter.mpr ⟨mem_univ _, u.isUnit⟩)
    (fun _ _ _ _ he => Units.ext he) ?_ (fun _ _ => rfl)
  intro x hx
  have hu : IsUnit x := (mem_filter.mp hx).2
  exact ⟨hu.unit, mem_univ _, hu.unit_spec⟩

theorem average_eq (q : Ideal (𝓞 F)) [Fintype (𝓞 F ⧸ q)] (a : 𝓞 F)
    (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    average q a χ = LocalEuler.avg χ (Ideal.Quotient.mk q a) := by
  unfold average LocalEuler.avg
  refine congrArg₂ (· / ·) (indicator (fun x => χ (Ideal.Quotient.mk q a * x))) ?_
  simpa using indicator (fun _ : 𝓞 F ⧸ q => (1 : ℂ))

/-- The three main terms summed over the exact level give precisely
the Euler contribution at that ideal. -/
theorem block [NumberField F] (q : Ideal (𝓞 F)) (hq : q ≠ ⊥) [Fintype (𝓞 F ⧸ q)]
    (a b c : 𝓞 F) :
    (∑ χ : AddChar (𝓞 F ⧸ q) ℂ with ExactLevel.Exact χ,
      average q a χ * average q b χ * average q c χ) = LocalEuler.idealTerm F q a b c := by
  rw [LocalEuler.idealTerm_eq F q hq, sum_filter]
  simp only [LocalEuler.exactTerm, ConductorImage.exact_iff_primitive, average_eq]

end UnitDescent
#print axioms UnitDescent.pullback
#print axioms UnitDescent.eq
#print axioms UnitDescent.average_eq
#print axioms UnitDescent.block
