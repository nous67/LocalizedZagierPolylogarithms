import ZagierIntegral
import ZagierLocalizationQuotient

/-!
# Integral presentations for the recursive symbols

The full module of formal sums uses all nondegenerate field arguments.
The maps are the specified boundary and period on each generator. The
integral and rational presentations both identify exactly their common
kernel, with no assumption about the rank of primitive periods.
-/
noncomputable section
open scoped TensorProduct Classical
namespace ZagierLocalization
set_option maxHeartbeats 1800000

variable {A B W : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup W] [Module ℚ W]
    (d : A →+ B) (p : A →+ W)

/-- Joint injectivity over the rationals uses only the integral condition. -/
theorem rational_joint (h : ∀ a, d a = 0 → p a = 0 → a = 0) (x : ℚ ⊗[ℤ] A)
    (hd : rational d x = 0) (hp : period p x = 0) : x = 0 := by
  obtain ⟨n,a,hn,he⟩ := clear x
  have h₁ : (1:ℚ) ⊗ₜ[ℤ] d a = 0 := by
    rw [← rational_tmul,← he,map_zsmul,hd,smul_zero]
  have h₂ : p a = 0 := by
    rw [← period_one,← he,map_zsmul,hp,smul_zero]
  obtain ⟨m,hm,he'⟩ := (torsion_iff _).mp h₁
  rw [← zsmul_zero hn x,he,torsion_iff]
  exact ⟨m,hm,h _ (by rw [map_zsmul,he']) (by rw [map_zsmul,h₂,smul_zero])⟩

end ZagierLocalization

namespace ZagierIntegral
open ZagierLocalization
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 3200

variable (F : Type) [Field F] (v : Values F) (j : ℕ)

abbrev FormalZ := Args F →₀ ℤ

def realize : FormalZ F →ₗ[ℤ] B F v j :=
  Finsupp.linearCombination ℤ (fun a : Args F => s F v j a.val)

def sumBoundary : FormalZ F →+ D F v j :=
  (Finsupp.linearCombination ℤ (fun a : Args F => raw F v j a.val)).toAddMonoidHom

def sumPeriods : FormalZ F →+ Reg F j :=
  (Finsupp.linearCombination ℤ (fun a : Args F => v j a.val)).toAddMonoidHom

@[simp] theorem realize_single (a : Args F) :
    realize F v j (Finsupp.single a 1) = s F v j a.val := by
  simp [realize,Finsupp.linearCombination_single]

theorem sumBoundary_eq (z : FormalZ F) : sumBoundary F v j z = δ F v j (realize F v j z) := by
  simp only [sumBoundary,realize,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
    Finsupp.sum,map_sum,map_zsmul]
  exact Finset.sum_congr rfl fun a _ => by rw [δ_symbol F v j a.val a.property]

theorem sumPeriods_eq (z : FormalZ F) : sumPeriods F v j z = π F v j (realize F v j z) := by
  simp only [sumPeriods,realize,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_apply,
    Finsupp.sum,map_sum,map_zsmul]
  exact Finset.sum_congr rfl fun a _ => by rw [π_symbol F v j a.val a.property]

theorem build_surj {Y : Type} [AddCommGroup Y] (d : F → Y) (p : F → Reg F j) :
    Function.Surjective (Finsupp.linearCombination ℤ
      (fun a : Args F => (build d p).s a.val)) := by
  let L := joint d p
  have he : Finsupp.linearCombination ℤ (fun a : Args F => (build d p).s a.val) =
      L.rangeRestrict := by
    ext a
    simp [LinearMap.comp_apply,Finsupp.lsingle_apply,Finsupp.linearCombination_single,build,a.property,L]
    rfl
  rw [he]
  intro b
  obtain ⟨x,hx⟩ := b.property
  exact ⟨x,Subtype.ext hx⟩

theorem realize_surj : Function.Surjective (realize F v j) := by
  cases j with
  | zero => exact build_surj F 0 (bot F) (v 0)
  | succ j => exact build_surj F (j+1) (fun a => s F v j a ⊗ₜ[ℤ] logZ F a) (v (j+1))

theorem relations : LinearMap.ker (realize F v j) = common (sumBoundary F v j) (sumPeriods F v j) := by
  apply SetLike.ext
  intro z
  rw [LinearMap.mem_ker,mem_common,sumBoundary_eq,sumPeriods_eq]
  exact ⟨fun h => by rw [h,map_zero,map_zero]; exact ⟨rfl,rfl⟩,
    fun h => inj F v j _ h.1 h.2⟩

def presentation :
    (FormalZ F ⧸ common (sumBoundary F v j) (sumPeriods F v j)) ≃ₗ[ℤ] B F v j :=
  (Submodule.quotEquivOfEq _ _ (relations F v j).symm).trans
    ((realize F v j).quotKerEquivOfSurjective (realize_surj F v j))

@[simp] theorem presentation_mk (z : FormalZ F) :
    presentation F v j (Submodule.Quotient.mk z) = realize F v j z := by
  rw [presentation,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

def rationalPresentation :
    ((ℚ ⊗[ℤ] FormalZ F) ⧸ commonQ (sumBoundary F v j) (sumPeriods F v j)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] B F v j) :=
  (commonEquiv (sumBoundary F v j) (sumPeriods F v j)).symm.trans
    (LinearEquiv.baseChange ℤ ℚ _ _ (presentation F v j))

@[simp] theorem rationalPresentation_tmul (t : ℚ) (z : FormalZ F) :
    rationalPresentation F v j ((commonQ (sumBoundary F v j) (sumPeriods F v j)).mkQ (t ⊗ₜ[ℤ] z)) =
      t ⊗ₜ[ℤ] realize F v j z := by
  rw [rationalPresentation,LinearEquiv.trans_apply,← commonEquiv_tmul,
    LinearEquiv.symm_apply_apply]
  change t ⊗ₜ[ℤ] presentation F v j (Submodule.Quotient.mk z) = _
  rw [presentation_mk]

theorem rational_inj (x : ℚ ⊗[ℤ] B F v j) :
    rational (δ F v j) x = 0 → period (π F v j) x = 0 → x = 0 :=
  rational_joint _ _ (inj F v j) x

end ZagierIntegral
#print axioms ZagierIntegral.realize_surj
#print axioms ZagierIntegral.presentation_mk
#print axioms ZagierIntegral.rationalPresentation_tmul
#print axioms ZagierIntegral.rational_inj
