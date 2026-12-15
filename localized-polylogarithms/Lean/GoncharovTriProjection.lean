import GoncharovSpecFinal

/-! # Projecting a cut from any finite stage to the formal quotient -/
open GoncharovCut.Presentation GoncharovCut.Presentation.Spec
namespace GoncharovBW

theorem descend_zero {K : Type} [Field K] [Infinite K] (n : ℕ) {y : A K}
    (h : cutMod (R n K) y = 0) :
    Full.descend (W K) (fullCompatible K) (bar K y) = 0 := by
  have hb : R n K ≤ LinearMap.ker (bar K) := by
    rw [bar_ker]
    exact R_le_all K n
  obtain ⟨u,rfl⟩ := (Arel K).mkQ_surjective y
  rw [bar_mkQ]
  change Full.cutLinear (W K) u = 0
  rw [← bar_cut]
  exact cutMod_factor LinearMap.id (bar K) hb h

end GoncharovBW
#print axioms GoncharovBW.descend_zero
