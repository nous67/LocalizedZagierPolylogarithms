import MainData

/-!
# The midpoint equation over a number field

Every prime ideal with residue field of order two contains the integer
two. Thus the coefficients (1, 1, -2) satisfy the local condition of
the counting theorem over every number field.
-/

noncomputable section
open NumberField
namespace Midpoint

variable (F : Type) [Field F] [NumberField F]

def coeff : MainData.Coeff F where
  a := 1
  b := 1
  c := -2
  ne := by simp
  ab := ⟨1,0,by simp⟩
  ac := ⟨1,0,by simp⟩
  bc := ⟨1,0,by simp⟩
  two := by
    intro p hp
    change Ideal.absNorm p.asIdeal = 2 at hp
    have h := Ideal.absNorm_mem p.asIdeal
    rw [hp] at h
    simpa only [one_mul,Nat.cast_ofNat] using p.asIdeal.neg_mem h

theorem equation (x y z : 𝓞 F) :
    (coeff F).a * x + (coeff F).b * y + (coeff F).c * z = 0 ↔ x + y = 2*z := by
  simp only [coeff,one_mul,neg_mul,← sub_eq_add_neg,sub_eq_zero]

theorem positive : 0 < (MainData.series (coeff F)).re :=
  (LocalEuler.singular_series F (coeff F).ne (coeff F).ab (coeff F).ac
    (coeff F).bc (coeff F).two).1

end Midpoint
#print axioms Midpoint.coeff
#print axioms Midpoint.equation
#print axioms Midpoint.positive
