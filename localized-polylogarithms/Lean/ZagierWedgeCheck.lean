import ZagierIntegral

/-!
# Comparing the weight-two boundary across integral wedge conventions

A skew pairing may have nonzero diagonal of order two. Doubling the
pairing therefore gives a map from the alternating exterior square.
The relation involving the multiplicative negative of a unit also
implies skew-symmetry by polarization.
-/
noncomputable section
open ZagierIntegral
namespace ZagierWedgeCheck
set_option maxHeartbeats 1500000

variable (F : Type) [Field F] {W : Type} [AddCommGroup W]
    (p : Additive Fˣ →ₗ[ℤ] Additive Fˣ →ₗ[ℤ] W)

theorem skew_of_modified
    (h : ∀ x : Fˣ, p (Additive.ofMul (-x)) (Additive.ofMul x) = 0) :
    ∀ x y, p x y + p y x = 0 := by
  let m := Additive.ofMul (-1 : Fˣ)
  have h' (x : Additive Fˣ) : p (m+x) x = 0 := by
    have he : m+x = Additive.ofMul (-x.toMul) := by
      rw [← neg_one_mul x.toMul]
      rfl
    rw [he]
    exact h x.toMul
  intro x y
  calc
    p x y + p y x =
        p (m+(x+y)) (x+y) - p (m+x) x - p (m+y) y := by
          simp only [map_add, LinearMap.add_apply]
          abel
    _ = 0 := by rw [h',h',h',sub_zero,sub_zero]

variable (hp : ∀ x y, p x y + p y x = 0)

def doubled : Additive Fˣ [⋀^Fin 2]→ₗ[ℤ] W where
  toFun v := p (v 0) (v 1) + p (v 0) (v 1)
  map_update_add' := by
    intro _ v i x y
    fin_cases i <;> simp [Function.update] <;> abel
  map_update_smul' := by
    intro _ v i c x
    fin_cases i <;> simp [Function.update,smul_add]
  map_eq_zero_of_eq' := by
    intro v i j h hij
    have he : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> first | contradiction | exact h | exact h.symm
    rw [he]
    exact hp _ _

def d : (⋀[ℤ]^2 (Additive Fˣ)) →+ W :=
  (exteriorPower.alternatingMapLinearEquiv (doubled F p hp)).toAddMonoidHom

theorem d_apply (x y : Additive Fˣ) :
    d F p hp (exteriorPower.ιMulti ℤ 2 ![x,y]) = (2:ℤ) • p x y := by
  rw [d,LinearMap.toAddMonoidHom_coe,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    two_smul]
  rfl

theorem d_bot (a : F) :
    d F p hp (bot F a) = (2:ℤ) • p (logZ F (1-a)) (logZ F a) :=
  d_apply F p hp _ _

end ZagierWedgeCheck
#print axioms ZagierWedgeCheck.skew_of_modified
#print axioms ZagierWedgeCheck.d_apply
#print axioms ZagierWedgeCheck.d_bot
