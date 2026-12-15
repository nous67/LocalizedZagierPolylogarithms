import PeriodCriterion

/-! # Positivity in real regulator coordinates -/

namespace BBDR
open scoped ComplexOrder

/-- The positive real coordinate in the zeta volume identity. -/
theorem zeta_positive (F : Type) [Field F] [NumberField F] (i : ℕ) :
    0 < (NumberField.dedekindZeta F (↑(i+2:ℕ))).re :=
  (Complex.pos_iff.mp (PeriodCriterion.dedekind_pos F i)).1

end BBDR

#print axioms BBDR.zeta_positive
