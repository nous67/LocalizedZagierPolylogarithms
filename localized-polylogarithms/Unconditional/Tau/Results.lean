import ProjectComparison
import ImaginaryQuadratic

/-!
# The project's statements, with no extra axioms

An index i stands for weight i+2. GlobalValue has unrestricted support,
and WindowValue asks for arguments in the prescribed open window.
-/
noncomputable section
namespace ZagierBridge.Results
open NumberField Module BBDR.PeriodDescent Eisenstein Compare Bloch
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 4200

variable (F : Type) [Field F] [NumberField F]

theorem to_global (i : ℕ) (w : Place F (i+2) → FormalZ F) (hs : closedSupport F (i+2) w)
    (hw : ∀ j, Cycle (w j)) (hd : determinant F (i+2) w ≠ 0)
    (hq : ∃ q : ℚ, q ≠ 0 ∧ dedekindZeta F (↑(i+2:ℕ)) =
      (((q:ℝ) * scale F (i+2) * determinant F (i+2) w : ℝ) : ℂ)) :
    GlobalValue F i := by
  let z : Tuple F i := fun j => ⟨w j,boundary (hw j) i⟩
  have e : det F i z = determinant F (i+2) w := by
    unfold det determinant
    exact congrArg (ZagierIntegral.basis F i).det (funext fun j => global_column i (w j) (hs j))
  exact ⟨z,by rw [e]; exact hd,by rw [e]; exact hq⟩

theorem eisenstein [IsCyclotomicExtension {3} ℚ F] (i : ℕ) : GlobalValue F i := by
  obtain ⟨w,hs,hw,hd,hq⟩ := all_weights F (n := i+2) (by omega)
  exact to_global F i w hs hw hd hq

theorem imaginary_odd [IsTotallyComplex F] (hF : finrank ℚ F = 2) (i : ℕ)
    (ho : Odd (i+2)) : GlobalValue F i := by
  obtain ⟨w,hs,hw,hd,hq⟩ := imaginary_quadratic_odd F hF (by omega) ho
  exact to_global F i w hs hw hd hq

theorem real_even [IsTotallyReal F] (hF : finrank ℚ F = 2) (i : ℕ)
    (he : Even (i+2)) (η : ℝ) : WindowValue F i η :=
  real_quadratic_even F hF (by omega) he η
    (fun w => ZagierIntegral.sumBoundary F (ZagierIntegral.globalValues F) i w = 0)
    (ZagierIntegral.classicalColumn F i)

/-- In weight two, no regulator comparison or rank assumption is needed
to localize an existing determinant over a totally imaginary field. -/
theorem window_two [IsTotallyComplex F] {η : ℝ} (hη : 0 < η)
    (hg : GlobalValue F 0) : WindowValue F 0 η := by
  obtain ⟨z,hd,hq⟩ := hg
  let w : Place F 2 → FormalZ F := fun j => (z j).val
  have hw : ∀ j, exteriorCycle (w j) := fun j => (boundary_two (w j)).mp (z j).property
  obtain ⟨u,hu,hs,_,he⟩ := Bloch.localize F hη w hw
  have e : (ZagierIntegral.basis F 0).det (fun j => ZagierIntegral.classicalColumn F 0 (u j)) =
      det F 0 z := by
    calc
      _ = determinant F 2 u := congrArg (ZagierIntegral.basis F 0).det
        (funext fun j => window_column 0 (u j) (hs j))
      _ = determinant F 2 w := he
      _ = det F 0 z := congrArg (ZagierIntegral.basis F 0).det
        (funext fun j => (global_column_two (w j)).symm)
  refine ⟨u,fun j => (boundary_two _).mpr (hu j),hs,?_⟩
  rw [e]
  exact ⟨hd,hq⟩

theorem eisenstein_local [IsCyclotomicExtension {3} ℚ F] {η : ℝ} (hη : 0 < η) :
    WindowValue F 0 η := by
  have : IsTotallyComplex F := nrRealPlaces_eq_zero_iff.mp
    (IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero (n := 3) F (by decide))
  exact window_two F hη (eisenstein F 0)

end ZagierBridge.Results
#print axioms ZagierBridge.Results.eisenstein
#print axioms ZagierBridge.Results.imaginary_odd
#print axioms ZagierBridge.Results.real_even
#print axioms ZagierBridge.Results.window_two
#print axioms ZagierBridge.Results.eisenstein_local
