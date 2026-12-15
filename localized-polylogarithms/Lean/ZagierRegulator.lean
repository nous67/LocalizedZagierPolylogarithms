import ZagierFinal

/-!
# A formulation using only a rational regulator and primitive symbols

The input is stated on the primitive quotient. Its determinant condition
concerns an arbitrary reference basis of the rational target. There is no
hypothesis about the rank or the size of the image of the symbol map.
-/
noncomputable section
open Module NumberField PeriodCriterion ZagierIntegral ZagierReference
open scoped Classical TensorProduct
namespace Zagier
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 600
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F] (i : ℕ)

structure Diagram where
  K : Type
  [addK : AddCommGroup K]
  [modK : Module ℚ K]
  k : Basis (Place F (i+2)) ℚ K
  reg : K →ₗ[ℚ] Reg F i
  independent : (basis F i).det (fun j => reg (k j)) ≠ 0
  ψ : ↥(Primitives F (globalValues F) i) →+ K
  commutes : ∀ x, reg (ψ x) = ((i+1).factorial : ℝ) • π F (globalValues F) i x.val

attribute [instance] Diagram.addK Diagram.modK
variable (R : Diagram F i)

theorem Diagram.extend :
    ∃ r : (ℝ ⊗[ℚ] R.K) ≃ₗ[ℝ] Reg F i, ∀ x : R.K, r ((1:ℝ) ⊗ₜ[ℚ] x) = R.reg x := by
  obtain ⟨hi,hs⟩ := ((basis F i).is_basis_iff_det (v := fun j => R.reg (R.k j))).mpr
    (isUnit_iff_ne_zero.mpr R.independent)
  let b : Basis (Place F (i+2)) ℝ (Reg F i) := Basis.mk hi hs.ge
  let r := (R.k.baseChange ℝ).equiv b (Equiv.refl _)
  let g : R.K →ₗ[ℚ] Reg F i :=
    (r.toLinearMap.restrictScalars ℚ).comp (TensorProduct.mk ℚ ℝ R.K 1)
  have h : g = R.reg := by
    apply R.k.ext
    intro j
    change r ((1:ℝ) ⊗ₜ[ℚ] R.k j) = R.reg (R.k j)
    rw [← Basis.baseChange_apply]
    exact (Basis.equiv_apply _ _ _ _).trans (Basis.mk_apply hi hs.ge j)
  exact ⟨r,fun x => LinearMap.congr_fun h x⟩

def Diagram.comparison : Comparison F (globalValues F) i where
  K := R.K
  k := R.k
  r := (R.extend F i).choose
  ψ := R.ψ.comp (onCycles F (globalValues F) i)
  reg z := by
    rw [(R.extend F i).choose_spec,AddMonoidHom.comp_apply,R.commutes,onCycles_period]

/-- The Borel proportionality concerns the reference regulator only. -/
def Diagram.borel : Prop :=
  ∃ a : ℚ, a ≠ 0 ∧ (NumberField.dedekindZeta F (↑(i+2:ℕ))).re =
    (a:ℝ) * scale F (i+2) * (basis F i).det (fun j => R.reg (R.k j))

theorem Diagram.covolume (h : R.borel F i) :
    (R.comparison F i).covolume F (globalValues F) i := by
  have hcol : (fun j => (R.comparison F i).r ((1:ℝ) ⊗ₜ[ℚ] (R.comparison F i).k j)) =
      (fun j => R.reg (R.k j)) := funext fun j => (R.extend F i).choose_spec (R.k j)
  unfold Comparison.covolume
  rwa [hcol]

variable (earlier : ∀ j, j < i → Nonempty (Diagram F j))

include earlier in
theorem lower_comparisons (j : ℕ) (hj : j < i) :
    Nonempty (Comparison F (globalValues F) j) :=
  ⟨(earlier j hj).some.comparison F j⟩

include earlier

theorem primitive_span : Submodule.span ℚ (Set.range R.ψ) = ⊤ := by
  apply top_unique
  have hs := regulator_rank F i (lower_comparisons F i earlier) (R.comparison F i)
  refine hs.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨x,rfl⟩
  exact ⟨onCycles F (globalValues F) i x,rfl⟩

theorem primitive_rank :
    finrank ℚ ↥(Submodule.span ℚ (Set.range R.ψ)) =
      if Even (i+2) then InfinitePlace.nrComplexPlaces F
      else InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
  rw [primitive_span F i R earlier, ← card_places F (i+2), ← finrank_eq_card_basis R.k]
  simp

variable {η : ℝ} (hη : 0 < η)
include hη

theorem local_primitive_basis :
    ∃ w : Place F (i+2) → ↥(Cycles F (globalValues F) i),
      (∀ j x, x ∈ (w j).val.support → region F η x.val) ∧
      (∃ B : Basis (Place F (i+2)) ℚ R.K, ∀ j,
        B j = R.ψ (onCycles F (globalValues F) i (w j))) ∧
      (basis F i).det (fun j => classicalColumn F i (w j).val) ≠ 0 :=
  localized_basis F i hη (lower_comparisons F i earlier) (R.comparison F i)

theorem classical_formula (h : R.borel F i) :
    ClassicalConclusion F (globalValues F) i η (R.comparison F i) :=
  determinant F i hη (lower_comparisons F i earlier) (R.comparison F i) (R.covolume F i h)

end Zagier
#print axioms Zagier.Diagram.extend
#print axioms Zagier.Diagram.covolume
#print axioms Zagier.lower_comparisons
#print axioms Zagier.primitive_span
#print axioms Zagier.primitive_rank
#print axioms Zagier.local_primitive_basis
#print axioms Zagier.classical_formula
