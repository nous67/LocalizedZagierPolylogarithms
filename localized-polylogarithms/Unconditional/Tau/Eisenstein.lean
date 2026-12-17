import EisensteinValues
import RealQuadratic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# An integral determinant in every weight over the third cyclotomic field

This is the unrestricted-support determinant. The same coefficient six works
for either argument. We prove both the exterior boundary and the tensor
boundary with arbitrary preceding symbols, so the integral cycle test applies
independently of any choice of relations on those preceding symbols.
-/
noncomputable section
namespace ZagierBridge.Eisenstein
open NumberField Module TauCeti.Polylog
open scoped Classical TensorProduct Real
set_option maxHeartbeats 1500000

def corrected (n : ℕ) (z : ℂ) : ℝ :=
  let y := ∑ j ∈ Finset.range n,
    ((2 ^ j * (bernoulli j : ℝ) / (j.factorial : ℝ) * Real.log ‖z‖ ^ j : ℝ) : ℂ) *
      polylog (↑(n - j) : ℤ) z
  if Even n then y.im else y.re

theorem corrected_unit {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    corrected n z = D n z := by
  unfold corrected
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [D]
  · intro j _ hj
    simp [hz,zero_pow hj]

variable {F : Type} [Field F]
abbrev Arg (F : Type) [Field F] := {x : F // x ≠ 0 ∧ x ≠ 1}

def last (a : Arg F) : Additive Fˣ := Additive.ofMul (Units.mk0 a.val a.property.1)
def first (a : Arg F) : Additive Fˣ :=
  Additive.ofMul (Units.mk0 (1 - a.val) (sub_ne_zero.mpr a.property.2.symm))

def Cycle (w : FormalZ F) : Prop :=
  (∑ a ∈ w.support, w a • (exteriorPower.ιMulti ℤ 2) ![first a,last a]) = 0 ∧
  ∀ (A : Type) [AddCommGroup A] (s : Arg F → A),
    (∑ a ∈ w.support, w a • (s a ⊗ₜ[ℤ] last a)) = 0

theorem six_cycle (a : Arg F) (ha : a.val ^ 6 = 1) :
    Cycle (Finsupp.single a (6:ℤ)) := by
  have h : (6:ℤ) • last a = 0 := by
    change (6:ℤ) • Additive.ofMul (Units.mk0 a.val a.property.1) = 0
    rw [show (6:ℤ) = ((6:ℕ):ℤ) by rfl, natCast_zsmul]
    apply Additive.toMul.injective
    change Units.mk0 a.val a.property.1 ^ (6:ℕ) = 1
    exact Units.ext ha
  rw [Cycle,Finsupp.support_single _ (by norm_num : (6:ℤ) ≠ 0)]
  simp only [Finset.sum_singleton,Finsupp.single_eq_same]
  constructor
  · let v := ![first a,last a]
    have e := (exteriorPower.ιMulti ℤ 2).map_update_smul v 1 (6:ℤ) (v 1)
    rw [Function.update_eq_self] at e
    refine e.symm.trans ((exteriorPower.ιMulti ℤ 2).map_coord_zero 1 ?_)
    rw [Function.update_self]
    exact h
  · intro A _ s
    rw [← TensorProduct.tmul_smul,h,TensorProduct.tmul_zero]

variable (F) [NumberField F]

def column (n : ℕ) (w : FormalZ F) : Place F n → ℝ := fun v =>
  ∑ a ∈ w.support, w a • corrected n (v.val.embedding a.val)

abbrev determinant (n : ℕ) (w : Place F n → FormalZ F) : ℝ :=
  (Pi.basisFun ℝ (Place F n)).det (fun j => column F n (w j))

variable [IsCyclotomicExtension {3} ℚ F]

theorem one_place (n : ℕ) : places F n = 1 := by
  rw [places_eq,IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 3) F (by decide),
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 3 F,ite_self,zero_add]
  decide

theorem degree : finrank ℚ F = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 3) F (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

theorem discriminant : discr F = -3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  norm_num [IsCyclotomicExtension.Rat.discr_prime 3 F]

theorem point_six (n : ℕ) : (point n)^6 = 1 := by
  unfold point
  split
  · rw [show 6 = 3*2 by decide,pow_mul,primitive.pow_eq_one,one_pow]
  · norm_num

theorem point_norm (n : ℕ) : ‖point n‖ = 1 := by
  unfold point
  split <;> simp [ω,Complex.norm_exp]

theorem realize (n : ℕ) :
    ∃ a : Arg F, a.val ^ 6 = 1 ∧ ∀ v : Place F n, v.val.embedding a.val = point n := by
  obtain ⟨v,hv⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card (Place F n) = 1 from one_place F n)
  obtain ⟨x,hx⟩ : ∃ x : F, v.val.embedding x = point n := by
    unfold point
    split
    · have h := (IsCyclotomicExtension.zeta_spec 3 ℚ F).map_of_injective v.val.embedding.injective
      obtain ⟨j,_,hj⟩ := h.eq_pow_of_pow_eq_one primitive.pow_eq_one
      exact ⟨IsCyclotomicExtension.zeta 3 ℚ F ^ j, by rw [map_pow,hj]⟩
    · exact ⟨-1,by simp⟩
  have h : x ^ 6 = 1 := v.val.embedding.injective (by rw [map_pow,hx,point_six,map_one])
  have hx0 : x ≠ 0 := fun e => by rw [e] at h; norm_num at h
  have hx1 : x ≠ 1 := by
    intro e
    rw [e,map_one,point] at hx
    split at hx
    · exact primitive.ne_one (by decide) hx.symm
    · norm_num at hx
  exact ⟨⟨x,hx0,hx1⟩,h,fun u => by rw [hv u]; exact hx⟩

theorem root_det {n : ℕ} (hn : 2 ≤ n) (a : Arg F)
    (ha : ∀ v : Place F n, v.val.embedding a.val = point n) :
    determinant F n (fun _ => Finsupp.single a (6:ℤ)) = 6 * D n (point n) := by
  have hc : Fintype.card (Place F n) = 1 := one_place F n
  obtain ⟨v,_⟩ := Fintype.card_eq_one_iff.mp hc
  rw [determinant,Basis.det_apply,Matrix.det_eq_elem_of_card_eq_one hc v,Basis.toMatrix_apply]
  change column F n (Finsupp.single a (6:ℤ)) v = _
  rw [column,Finsupp.support_single _ (by norm_num : (6:ℤ) ≠ 0),
    Finset.sum_singleton,Finsupp.single_eq_same,ha,corrected_unit hn (point_norm n),zsmul_eq_mul]
  norm_num

def closedSupport (n : ℕ) (w : Place F n → FormalZ F) : Prop :=
  ∀ j, ∀ a ∈ (w j).support, ∀ v : Place F n, ‖v.val.embedding a.val‖ ≤ 1

/-- An unconditional one-by-one Zagier determinant. No localization is asserted. -/
theorem all_weights {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : Place F n → FormalZ F, closedSupport F n w ∧ (∀ j, Cycle (w j)) ∧ determinant F n w ≠ 0 ∧
      ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F n =
        (((q:ℝ) * scale F n * determinant F n w : ℝ) : ℂ) := by
  obtain ⟨a,ha,he⟩ := realize F n
  let w : Place F n → FormalZ F := fun _ => Finsupp.single a (6:ℤ)
  obtain ⟨q,hq⟩ := special_value F hn
  have hz : dedekindZeta F n ≠ 0 := TauCeti.dedekindZeta_ne_zero_of_one_lt_re
    (by rw [Complex.natCast_re]; exact_mod_cast hn)
  have hv : dedekindZeta F n = ((((q/6:ℚ):ℝ) * scale F n * determinant F n w : ℝ) : ℂ) := by
    have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by positivity
    apply mul_right_cancel₀ h3
    rw [hq,scale,degree,one_place,discriminant,show determinant F n w = _ from root_det F hn a he]
    norm_num
    field_simp
  refine ⟨w,?_,fun _ => six_cycle a ha,?_,q/6,?_,hv⟩
  · intro j b hb v
    have hba : b = a := by simpa [w] using hb
    rw [hba,he,point_norm]
  · intro h
    exact hz (by rw [hv,h]; simp)
  · intro h
    exact hz (by rw [hv,h]; simp)

end ZagierBridge.Eisenstein
#print axioms ZagierBridge.Eisenstein.six_cycle
#print axioms ZagierBridge.Eisenstein.all_weights
