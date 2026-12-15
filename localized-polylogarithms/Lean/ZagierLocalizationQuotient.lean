import ZagierLocalization

/-!
# The common-kernel symbol quotient

An integral relation among boundary and period values becomes zero
after rationalization exactly when its period is zero and the boundary
is torsion. The denominator argument extends this to arbitrary rational
vectors, giving a canonical equivalence of the two quotient spaces.
-/
noncomputable section
open scoped TensorProduct
namespace ZagierLocalization
set_option maxHeartbeats 2000000

variable {A B W : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup W] [Module ℚ W] (d : A →+ B) (p : A →+ W)

/-- The relations defining the integral joint image. -/
def common : Submodule ℤ A := LinearMap.ker d.toIntLinearMap ⊓ LinearMap.ker p.toIntLinearMap

/-- The corresponding relations on rational formal sums. -/
def commonQ : Submodule ℚ (ℚ ⊗[ℤ] A) := LinearMap.ker (rational d) ⊓ LinearMap.ker (period p)

omit [Module ℚ W] in
@[simp] theorem mem_common (a : A) : a ∈ common d p ↔ d a = 0 ∧ p a = 0 := Iff.rfl

@[simp] theorem mem_commonQ (x : ℚ ⊗[ℤ] A) :
    x ∈ commonQ d p ↔ rational d x = 0 ∧ period p x = 0 := Iff.rfl

theorem common_torsion (a : A) :
    (1 : ℚ) ⊗ₜ[ℤ] (common d p).mkQ a = 0 ↔
      (1 : ℚ) ⊗ₜ[ℤ] d a = 0 ∧ p a = 0 := by
  rw [torsion_iff,torsion_iff]
  constructor
  · rintro ⟨n,hn,he⟩
    rw [← map_zsmul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_common,
      map_zsmul,map_zsmul,zsmul_zero hn.ne' (p a)] at he
    exact ⟨⟨n,hn,he.1⟩,he.2⟩
  · rintro ⟨⟨n,hn,he⟩,hp⟩
    refine ⟨n,hn,?_⟩
    rw [← map_zsmul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,mem_common,
      map_zsmul,map_zsmul,hp,smul_zero]
    exact ⟨he,rfl⟩

theorem ker_common :
    LinearMap.ker ((common d p).mkQ.baseChange ℚ) = commonQ d p := by
  change _ = LinearMap.ker (rational d) ⊓ LinearMap.ker (period p)
  rw [← LinearMap.ker_prod]
  apply ker_eq_of_integral
  intro a
  rw [LinearMap.baseChange_tmul,common_torsion]
  change _ ↔ (rational d ((1:ℚ) ⊗ₜ[ℤ] a),period p ((1:ℚ) ⊗ₜ[ℤ] a)) = (0,0)
  rw [rational_tmul, period_one, Prod.ext_iff]

theorem common_range :
    LinearMap.range ((common d p).subtype.baseChange ℚ) = commonQ d p := by
  rw [← ker_common]
  apply SetLike.ext
  intro x
  exact (Module.Flat.lTensor_exact ℚ (LinearMap.exact_subtype_mkQ (common d p)) x).symm

theorem mkQ_surjective (S : Submodule ℤ A) : Function.Surjective (S.mkQ.baseChange ℚ) :=
  LinearMap.lTensor_surjective ℚ S.mkQ_surjective

def commonEquiv :
    (ℚ ⊗[ℤ] (A ⧸ common d p)) ≃ₗ[ℚ] ((ℚ ⊗[ℤ] A) ⧸ commonQ d p) :=
  (LinearMap.quotKerEquivOfSurjective _ (mkQ_surjective (common d p))).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_common d p))

theorem commonEquiv_apply (x : ℚ ⊗[ℤ] A) :
    commonEquiv d p ((common d p).mkQ.baseChange ℚ x) = (commonQ d p).mkQ x := by
  let q := (common d p).mkQ.baseChange ℚ
  let E := q.quotKerEquivOfSurjective (mkQ_surjective (common d p))
  change (Submodule.quotEquivOfEq _ _ (ker_common d p)) (E.symm (q x)) = _
  have he : E.symm (q x) = Submodule.Quotient.mk x :=
    E.symm_apply_eq.mpr (LinearMap.quotKerEquivOfSurjective_apply_mk q _ x).symm
  rw [he,Submodule.quotEquivOfEq_mk]
  rfl

@[simp] theorem commonEquiv_tmul (t : ℚ) (a : A) :
    commonEquiv d p (t ⊗ₜ[ℤ] (common d p).mkQ a) = (commonQ d p).mkQ (t ⊗ₜ[ℤ] a) :=
  commonEquiv_apply d p (t ⊗ₜ[ℤ] a)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
    (D : (ℚ ⊗[ℤ] A) →ₗ[ℚ] V) (P : (ℚ ⊗[ℤ] A) →ₗ[ℚ] W)
    (hd : ∀ a, D ((1:ℚ) ⊗ₜ[ℤ] a) = 0 ↔ (1:ℚ) ⊗ₜ[ℤ] d a = 0)
    (hp : ∀ a, P ((1:ℚ) ⊗ₜ[ℤ] a) = p a)

include hd hp in
theorem commonQ_eq :
    commonQ d p = LinearMap.ker D ⊓ LinearMap.ker P := by
  unfold commonQ
  rw [ker_eq_of_integral (rational d) D (fun a => (hd a).symm),
      ker_eq_of_integral (period p) P (fun a => by rw [period_one,hp])]

def compareQuotient (hd : ∀ a, D ((1:ℚ) ⊗ₜ[ℤ] a) = 0 ↔ (1:ℚ) ⊗ₜ[ℤ] d a = 0)
    (hp : ∀ a, P ((1:ℚ) ⊗ₜ[ℤ] a) = p a) :
    (ℚ ⊗[ℤ] (A ⧸ common d p)) ≃ₗ[ℚ] ((ℚ ⊗[ℤ] A) ⧸ (LinearMap.ker D ⊓ LinearMap.ker P)) :=
  (commonEquiv d p).trans (Submodule.quotEquivOfEq _ _ (commonQ_eq d p D P hd hp))

include hd hp in
@[simp] theorem compareQuotient_tmul (t : ℚ) (a : A) :
    compareQuotient d p D P hd hp (t ⊗ₜ[ℤ] (common d p).mkQ a) =
      (LinearMap.ker D ⊓ LinearMap.ker P).mkQ (t ⊗ₜ[ℤ] a) := by
  rw [compareQuotient,LinearEquiv.trans_apply,commonEquiv_tmul,
    Submodule.mkQ_apply,Submodule.quotEquivOfEq_mk,Submodule.mkQ_apply]

end ZagierLocalization
#print axioms ZagierLocalization.common_torsion
#print axioms ZagierLocalization.common_range
#print axioms ZagierLocalization.commonEquiv_tmul
#print axioms ZagierLocalization.compareQuotient_tmul
