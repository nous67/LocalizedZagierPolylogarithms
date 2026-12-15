import GoncharovPolySpecialize

/-!
# A scalar expression on four vertices

The five classical terms are the negative of correction3. A constant
is subtracted on nonconstant quadruples so that a triple collision
has zero value. All ratios use the field's total division.
-/
noncomputable section
open scoped Classical
namespace GoncharovBW
set_option maxHeartbeats 2200000
variable {F : Type} [Field F] (P : F → ℝ)

def quadValue (a b c d : F) : ℝ :=
  P ((c-b)/(a-b)) + P ((d-c)/(b-c)) + P ((a-d)/(c-d)) + P ((b-a)/(d-a)) -
    P (((d-a)*(c-b))/((b-a)*(c-d))) - P 1

def quad (a b c d : F) : ℝ :=
  if a=b ∧ b=c ∧ c=d then 0 else quadValue P a b c d

theorem quadValue_rotate (hi : ∀ x : F, P x⁻¹ = P x) (a b c d : F) :
    quadValue P b c d a = quadValue P a b c d := by
  have he : ((a-b)*(d-c))/((c-b)*(d-a)) = (((d-a)*(c-b))/((b-a)*(c-d)))⁻¹ := by
    rw [inv_div,mul_comm (d-a),← neg_sub b a,← neg_sub c d,neg_mul_neg]
  rw [quadValue,quadValue,he,hi]
  ring

theorem quad_rotate (hi : ∀ x : F, P x⁻¹ = P x) (a b c d : F) :
    quad P b c d a = quad P a b c d := by
  rw [quad,quad,quadValue_rotate P hi]
  congr 1
  apply propext
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> subst_vars <;> simp

theorem quad_map (m t : F) (hm : m ≠ 0) (a b c d : F) :
    quad P (m*a+t) (m*b+t) (m*c+t) (m*d+t) = quad P a b c d := by
  have sub (x y : F) : m*x+t-(m*y+t) = m*(x-y) := by ring
  have prod (x y : F) : m*x*(m*y)=m^2*(x*y) := by ring
  simp only [quad,add_left_inj,mul_right_inj' hm,quadValue,sub,prod,
    mul_div_mul_left _ _ hm,mul_div_mul_left _ _ (pow_ne_zero 2 hm)]

theorem quad_sparse (h0 : P 0 = 0) (x : F) : quad P 0 0 0 x = 0 := by
  by_cases hx : x = 0
  · simp [quad,hx]
  simp [quad,quadValue,h0,hx,Ne.symm hx]

end GoncharovBW
#print axioms GoncharovBW.quadValue_rotate
#print axioms GoncharovBW.quad_rotate
#print axioms GoncharovBW.quad_map
#print axioms GoncharovBW.quad_sparse
