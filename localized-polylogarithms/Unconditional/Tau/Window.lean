import BlochRealization
import WindowCore
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Integral localization in the actual pre-Bloch group

Over totally imaginary number fields the domain of archimedean propagation
contains every exceptional unit. Therefore one can use the integral quotient
by the subgroup of window classes, without tensoring with the rationals.
-/
noncomputable section
namespace ZagierBridge.Bloch
open TauCeti NumberField Eisenstein GoncharovArch
open scoped Classical
set_option maxHeartbeats 1800000

variable (F : Type) [Field F] [NumberField F]

omit [NumberField F] in
theorem symbol_five : GoncharovDilogr.FiveRelation (preBlochSymbol (A := F)) := by
  intro x y hx _ hy hy' _
  have h : 1 - y ≠ 0 := sub_ne_zero.mpr hy'.symm
  apply preBlochSymbol_fiveTerm_of_mul_eq
  refine ⟨hy,hy',div_mul_cancel₀ _ hx,?_,div_mul_cancel₀ _ h⟩
  field_simp
  ring

def windowClasses (η : ℝ) : Submodule ℤ (preBloch F) :=
  (Finsupp.supported ℤ ℤ {a : Arg F | region F η a.val}).map (classOf F)

theorem symbol_local {η : ℝ} (hη : 0 < η) {x : F} (hx : emb F x ∈ Ω F) :
    preBlochSymbol x ∈ windowClasses F η := by
  let S := windowClasses F η
  let f : F → preBloch F ⧸ S := fun y => S.mkQ (preBlochSymbol y)
  have hf : GoncharovDilogr.FiveRelation f := by
    intro a b ha ha' hb hb' hab
    simpa only [f,map_sub,map_add,map_zero] using
      congrArg S.mkQ (symbol_five F a b ha ha' hb hb' hab)
  have hz : ∀ y, region F η y → f y = 0 := by
    intro y hy
    by_cases h : y ≠ 0 ∧ y ≠ 1
    · let a : Arg F := ⟨y,h⟩
      apply (Submodule.Quotient.mk_eq_zero S).mpr
      refine ⟨Finsupp.single a 1, Finsupp.single_mem_supported _ _ hy, ?_⟩
      simp [classOf,a]
    · have hn : y ∉ exceptionalUnits F := fun hm => h (mem_exceptionalUnits_iff_ne.mp hm)
      simp [f,preBlochSymbol_eq_zero_of_notMem_exceptionalUnits hn]
  exact (Submodule.Quotient.mk_eq_zero S).mp
    (vanish F f η hη hf hz (by simp [f]) x hx)

variable [IsTotallyComplex F]

theorem window_top {η : ℝ} (hη : 0 < η) : windowClasses F η = ⊤ := by
  suffices h : (windowClasses F η).toAddSubgroup = ⊤ by
    exact top_unique fun x _ => (show x ∈ (windowClasses F η).toAddSubgroup by rw [h]; trivial)
  apply eq_top_of_forall_preBlochSymbol_mem
  intro x hx
  obtain ⟨h₀,h₁⟩ := mem_exceptionalUnits_iff_ne.mp hx
  exact symbol_local F hη (omega_mem F x h₀ h₁ (fun v hv =>
    (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex v) hv).elim))

theorem local_representative {η : ℝ} (hη : 0 < η) (c : preBloch F) :
    ∃ w : FormalZ F, (∀ a ∈ w.support, region F η a.val) ∧ classOf F w = c := by
  have h : c ∈ windowClasses F η := by rw [window_top F hη]; trivial
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,fun _ ha => (Finsupp.mem_supported ℤ w).mp hw ha,rfl⟩

theorem local_cycle {η : ℝ} (hη : 0 < η) (w : FormalZ F) (hw : exteriorCycle w) :
    ∃ u : FormalZ F, exteriorCycle u ∧ (∀ a ∈ u.support, region F η a.val) ∧
      classOf F u = classOf F w ∧ column F 2 u = column F 2 w := by
  obtain ⟨u,hu,he⟩ := local_representative F hη (classOf F w)
  exact ⟨u,(class_mem u).mp (he.symm ▸ (class_mem w).mpr hw),hu,he,same_column he⟩

end ZagierBridge.Bloch
#print axioms ZagierBridge.Bloch.window_top
#print axioms ZagierBridge.Bloch.local_cycle
