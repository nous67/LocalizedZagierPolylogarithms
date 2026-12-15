import ConductorImage
import RoughPrime

/-!
# A large prime survives at an image level

Two relatively prime multipliers cannot both remove the same prime
divisor of the original conductor.
-/
open NumberField
namespace LargeLevel
variable {F : Type} [Field F] [NumberField F]

theorem either {q r s : Ideal (𝓞 F)} {a b : 𝓞 F}
    (hq : q ≠ ⊥) (hab : IsCoprime a b)
    (ha : q = (q ⊔ Ideal.span {a}) * r) (hb : q = (q ⊔ Ideal.span {b}) * s)
    {p : RoughPrime.Pr F} (hp : q ≤ p.asIdeal) :
    r ≤ p.asIdeal ∨ s ≤ p.asIdeal := by
  have aux {c : 𝓞 F} {u : Ideal (𝓞 F)} (h : q = (q ⊔ Ideal.span {c}) * u)
      (hc : c ∉ p.asIdeal) : u ≤ p.asIdeal := by
    intro x hx
    exact (p.isPrime.mem_or_mem (hp ((ConductorImage.mul_mem_iff c h hq x).mpr hx))).resolve_left hc
  by_cases hx : a ∈ p.asIdeal
  · right
    apply aux hb
    intro hy
    obtain ⟨v,w,hvw⟩ := hab
    apply p.isPrime.ne_top
    exact (Ideal.eq_top_iff_one _).mpr (hvw ▸
      p.asIdeal.add_mem (p.asIdeal.mul_mem_left v hx) (p.asIdeal.mul_mem_left w hy))
  · exact Or.inl (aux ha hx)

end LargeLevel
#print axioms LargeLevel.either
