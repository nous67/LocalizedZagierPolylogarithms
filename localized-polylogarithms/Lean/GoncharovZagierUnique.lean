import GoncharovZagierTransfer

/-!
# Uniqueness of the normalized periods

A family satisfying the primitive determinant and the local formula
forces the simultaneous letters to span. Therefore any other family
which agrees on those letters agrees on the entire classical spaces
in the indicated range of weights.
-/

noncomputable section
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 440000
set_option synthInstance.maxSize 860
set_option maxRecDepth 4000

variable (F : Type) [Field F] [NumberField F] (i : ℕ) (η : ℝ) (hη : 0 < η)
    (p q : Periods F)

include hη in
theorem unique_symbol_values (hp : PeriodInput F i η p) (hq : SymbolValues F i η q) :
    ∀ j, j ≤ i → p j = q j := by
  have hs := (depth_from_periods F i η hη p hp).1
  intro j hj
  let k : Fin (i+1) := ⟨j,by omega⟩
  let P : (formal F).Letters i →ₗ[ℚ] ↥((formal F).K (j+2)) :=
    LinearMap.proj (φ:=fun m : Fin (i+1) => ↥((formal F).K (degree i m))) k
  have he : (p j).comp P = (q j).comp P := by
    apply LinearMap.ext_on hs
    rintro _ ⟨x,rfl⟩
    exact funext fun σ => (hp.symbol j hj x σ).trans (hq j hj x σ).symm
  have hP : Function.Surjective P := LinearMap.proj_surjective
    (φ:=fun m : Fin (i+1) => ↥((formal F).K (degree i m))) k
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := hP y
  exact LinearMap.congr_fun he v

include hη in
theorem unique_global_local (h : GlobalValues F i p) (hq : SymbolValues F i η q)
    (hb : PrimitiveBound F i) : ∀ j, j ≤ i → p j = q j :=
  unique_symbol_values F i η hη p q
    ⟨global_periods F i p h hb,global_local F i η p h⟩ hq

theorem unique_values (h : GlobalValues F i p) (hq : GlobalValues F i q)
    (hb : PrimitiveBound F i) : ∀ j, j ≤ i → p j = q j :=
  unique_global_local F i 1 one_pos p q h (global_local F i 1 q hq) hb

include hη in
theorem global_of_local (h : GlobalValues F i p) (hq : SymbolValues F i η q)
    (hb : PrimitiveBound F i) : GlobalValues F i q := by
  intro j hj
  rw [← unique_global_local F i η hη p q h hq hb j hj]
  exact h j hj

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms unique_symbol_values
#print axioms unique_global_local
#print axioms unique_values
#print axioms global_of_local
