import UnitDescent

/-!
# Unit factors in the main term

At a modulus where each prescribed multiplier is a unit, it permutes
the unit residues. Thus the three multipliers disappear from the
exact-conductor term independently.
-/
noncomputable section
open NumberField Finset
open scoped Classical
namespace FrozenUnitAverage

variable {F : Type} [Field F]

/-- A prescribed multiplier invertible modulo the current ideal
does not change the normalized Fourier average on the units. -/
theorem eq (q : Ideal (𝓞 F)) [Fintype (𝓞 F ⧸ q)] (a x : 𝓞 F)
    (hx : IsUnit (Ideal.Quotient.mk q x)) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    UnitDescent.average q (a*x) χ = UnitDescent.average q a χ := by
  unfold UnitDescent.average
  refine congrArg (· / (Fintype.card (𝓞 F ⧸ q)ˣ : ℂ)) ?_
  refine Fintype.sum_equiv (Equiv.mulLeft hx.unit) _ _ fun u => ?_
  change χ (Ideal.Quotient.mk q (a*x) * u.val) =
    χ (Ideal.Quotient.mk q a * (hx.unit * u).val)
  rw [map_mul (Ideal.Quotient.mk q) a x, mul_assoc, Units.val_mul, hx.unit_spec]

/-- The exact Euler block is unchanged when the coefficients are
multiplied by three possibly different units at that modulus. -/
theorem term (F : Type) [Field F] [NumberField F] (q : Ideal (𝓞 F)) (hq : q ≠ ⊥)
    (a b c x y z : 𝓞 F) (hx : IsUnit (Ideal.Quotient.mk q x))
    (hy : IsUnit (Ideal.Quotient.mk q y)) (hz : IsUnit (Ideal.Quotient.mk q z)) :
    LocalEuler.idealTerm F q (a*x) (b*y) (c*z) = LocalEuler.idealTerm F q a b c := by
  letI : Finite (𝓞 F ⧸ q) := (Ideal.absNorm_ne_zero_iff q).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hq)
  letI := Fintype.ofFinite (𝓞 F ⧸ q)
  rw [← UnitDescent.block q hq, ← UnitDescent.block q hq]
  refine sum_congr rfl fun χ _ => ?_
  rw [eq q a x hx χ, eq q b y hy χ, eq q c z hz χ]

end FrozenUnitAverage
#print axioms FrozenUnitAverage.eq
#print axioms FrozenUnitAverage.term
