import SliceAnalyticChainRule
import SlicePolylog

/-!
# Coordinate derivatives of the logarithm and polylogarithm chain
-/
noncomputable section
open SliceTop PeriodCriterion
open scoped Classical
namespace SliceAnalytic
set_option maxHeartbeats 1800000
variable {J : Type*} [Fintype J] {U : Set (J → ℂ)} (hu : Admissible U)

include hu in
theorem point_analytic {N : ℕ} (s : Slot J N) :
    AnalyticOnNhd ℂ (fun z => point N z s) U := by
  intro z hz
  rcases s with ⟨j,_|k⟩
  · exact scalar_analytic (i:=j) (z:=z) (SlicePolylog.log_analytic (hu z hz j).1)
  · exact scalar_analytic (i:=j) (z:=z) (SlicePolylog.analytic (k.val+1) (hu z hz j).2)

theorem deriv_coord (z : J → ℂ) (j i : J) :
    fderiv ℂ (fun y : J → ℂ => y i) z (Pi.single j 1) =
      if i = j then 1 else 0 :=
  scalar_deriv (f:=id) (i:=i) (z:=z) (hasDerivAt_id _) j

include hu

theorem deriv_log (z : U) (j i : J) :
    z.val j * fderiv ℂ (fun y : J → ℂ => Complex.log (y i)) z.val (Pi.single j 1) =
      if i = j then 1 else 0 := by
  obtain ⟨hs,_⟩ := hu _ z.property i
  rw [scalar_deriv (i:=i) (z:=z.val) (SlicePolylog.log hs)]
  split
  · next h => subst j; exact mul_inv_cancel₀ (Complex.slitPlane_ne_zero hs)
  · exact mul_zero _

theorem deriv_first (z : U) (j i : J) :
    (1-z.val j) * fderiv ℂ (fun y : J → ℂ => polylog 1 (y i)) z.val (Pi.single j 1) =
      if i = j then 1 else 0 := by
  obtain ⟨_,hn⟩ := hu _ z.property i
  rw [scalar_deriv (i:=i) (z:=z.val) (SlicePolylog.first hn)]
  split
  · next h => subst j; exact mul_inv_cancel₀ (Complex.slitPlane_ne_zero (SlicePolylog.one_sub_slit hn))
  · exact mul_zero _

theorem deriv_next (z : U) (j i : J) (m : ℕ) :
    z.val j * fderiv ℂ (fun y : J → ℂ => polylog (m+1) (y i)) z.val (Pi.single j 1) =
      if i = j then polylog m (z.val i) else 0 := by
  obtain ⟨hs,hn⟩ := hu _ z.property i
  have hne := Complex.slitPlane_ne_zero hs
  rw [scalar_deriv (i:=i) (z:=z.val) (SlicePolylog.next m hn hne)]
  split
  · next h => subst j; exact mul_inv_cancel_left₀ hne _
  · exact mul_zero _

end SliceAnalytic
#print axioms SliceAnalytic.point_analytic
#print axioms SliceAnalytic.deriv_coord
#print axioms SliceAnalytic.deriv_log
#print axioms SliceAnalytic.deriv_first
#print axioms SliceAnalytic.deriv_next
