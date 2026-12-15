import Mathlib

/-!
# Integral primitives after tensoring with the rationals

No generation or torsion assumptions on the source or boundary group
are needed. Flatness gives the canonical kernel equivalence. The
localization criterion describes exactly which integral representatives
are rational cycles, even when the boundary group has torsion.
-/
noncomputable section
open scoped TensorProduct
namespace ZagierLocalization
set_option maxHeartbeats 1600000

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

abbrev rational (d : A →+ B) : (ℚ ⊗[ℤ] A) →ₗ[ℚ] (ℚ ⊗[ℤ] B) :=
  d.toIntLinearMap.baseChange ℚ

@[simp] theorem rational_tmul (d : A →+ B) (q : ℚ) (a : A) :
    rational d (q ⊗ₜ[ℤ] a) = q ⊗ₜ[ℤ] d a := rfl

def primitiveEquiv (d : A →+ B) :
    (ℚ ⊗[ℤ] ↥d.ker) ≃ₗ[ℚ] LinearMap.ker (rational d) :=
  LinearMap.tensorKerEquiv ℚ ℚ d.toIntLinearMap

@[simp] theorem primitiveEquiv_tmul (d : A →+ B) (q : ℚ) (a : d.ker) :
    (primitiveEquiv d (q ⊗ₜ[ℤ] a)).val = q ⊗ₜ[ℤ] (a : A) := rfl

theorem primitiveEquiv_val (d : A →+ B) (x : ℚ ⊗[ℤ] ↥d.ker) :
    (primitiveEquiv d x).val = rational d.ker.subtype x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul => rfl
  | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]

theorem clear (x : ℚ ⊗[ℤ] A) :
    ∃ (n : ℤ) (a : A), n ≠ 0 ∧ n • x = (1 : ℚ) ⊗ₜ[ℤ] a := by
  obtain ⟨⟨a,n⟩,hn⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ A 1) x
  exact ⟨n,a,nonZeroDivisors.coe_ne_zero n,hn⟩

theorem torsion_iff (a : A) :
    (1 : ℚ) ⊗ₜ[ℤ] a = 0 ↔ ∃ n : ℤ, 0 < n ∧ n • a = 0 := by
  rw [show (1 : ℚ) ⊗ₜ[ℤ] a = TensorProduct.mk ℤ ℚ A 1 a from rfl,
    IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)]
  constructor
  · rintro ⟨n,hn⟩
    change (n : ℤ) • a = 0 at hn
    exact ⟨(n : ℤ)^2,sq_pos_of_ne_zero (nonZeroDivisors.coe_ne_zero n),
      by rw [pow_two,mul_smul,hn,smul_zero]⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨⟨n,mem_nonZeroDivisors_of_ne_zero hn.ne'⟩,h⟩

theorem integral_cycle_iff (d : A →+ B) (a : A) :
    rational d ((1 : ℚ) ⊗ₜ[ℤ] a) = 0 ↔ ∃ n : ℤ, 0 < n ∧ n • a ∈ d.ker := by
  rw [rational_tmul, torsion_iff]
  simp only [AddMonoidHom.mem_ker,map_zsmul]

theorem clear_primitive (d : A →+ B) (x : LinearMap.ker (rational d)) :
    ∃ (n : ℤ) (a : d.ker), 0 < n ∧ n • x.val = (1 : ℚ) ⊗ₜ[ℤ] (a : A) := by
  obtain ⟨n,a,hn,he⟩ := clear ((primitiveEquiv d).symm x)
  have h := congrArg (primitiveEquiv d) he
  rw [map_zsmul,LinearEquiv.apply_symm_apply] at h
  have h' : n • x.val = (1 : ℚ) ⊗ₜ[ℤ] (a : A) := congrArg Subtype.val h
  refine ⟨n^2,n • a,sq_pos_of_ne_zero hn,?_⟩
  rw [pow_two,mul_smul,h']
  exact (map_zsmul (TensorProduct.mk ℤ ℚ A 1) n (a : A)).symm

variable {U W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]

def period (p : A →+ W) : (ℚ ⊗[ℤ] A) →ₗ[ℚ] W :=
  p.toIntLinearMap.liftBaseChange ℚ

@[simp] theorem period_tmul (p : A →+ W) (q : ℚ) (a : A) :
    period p (q ⊗ₜ[ℤ] a) = q • p a := rfl

@[simp] theorem period_one (p : A →+ W) (a : A) :
    period p ((1:ℚ) ⊗ₜ[ℤ] a) = p a := by rw [period_tmul,one_smul]

theorem zsmul_zero {n : ℤ} (hn : n ≠ 0) (u : U) : n • u = 0 ↔ u = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℚ n u]
  exact smul_eq_zero.trans (or_iff_right (by exact_mod_cast hn : (n:ℚ) ≠ 0))

theorem ker_eq_of_integral (f : (ℚ ⊗[ℤ] A) →ₗ[ℚ] U) (g : (ℚ ⊗[ℤ] A) →ₗ[ℚ] W)
    (h : ∀ a, f ((1:ℚ) ⊗ₜ[ℤ] a) = 0 ↔ g ((1:ℚ) ⊗ₜ[ℤ] a) = 0) :
    LinearMap.ker f = LinearMap.ker g := by
  apply SetLike.ext
  intro x
  obtain ⟨n,a,hn,he⟩ := clear x
  simpa only [← he,map_zsmul,zsmul_zero hn,LinearMap.mem_ker] using h a

end ZagierLocalization
#print axioms ZagierLocalization.primitiveEquiv
#print axioms ZagierLocalization.clear_primitive
#print axioms ZagierLocalization.integral_cycle_iff
#print axioms ZagierLocalization.ker_eq_of_integral
