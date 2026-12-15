import GoncharovPeriodTestsJoin

/-!
# Two local identities imply every coordinate test for the recursive period map

Only the two most recent logarithms enter the symmetry identity.
At the weight-two end the exterior pair and one logarithm have zero
exterior product. Both identities are equations of linear maps, and
neither refers to the iterated coordinates or the number of carried slots.
-/
noncomputable section
open scoped Classical TensorProduct
open GoncharovTensor GoncharovCut DirectSymbol
namespace GoncharovPeriod
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 720
set_option maxRecDepth 3600

theorem fixed_rTensor {E H D : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup H] [Module ℝ H] [AddCommGroup D] [Module ℝ D]
    (f : E →ₗ[ℝ] H) (g : Module.End ℝ D) (z : E ⊗[ℝ] D)
    (hz : g.lTensor E z = z) :
    g.lTensor H (f.rTensor D z) = f.rTensor D z := by
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hz]

theorem fixed_read {E D I : Type*} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup D] [Module ℝ D] [Fintype I]
    (p : (ℝ ⊗[ℚ] E) →ₗ[ℝ] (I → ℝ)) (i : I) (g : Module.End ℝ D)
    (z : (ℝ ⊗[ℚ] E) ⊗[ℝ] D) (hz : g.lTensor _ z = z) :
    g (read p D z i) = read p D z i := by
  have h (u : (ℝ ⊗[ℚ] E) ⊗[ℝ] D) :
      g (read p D u i) = read p D (g.lTensor _ u) i := by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    | tmul a b => rw [LinearMap.lTensor_tmul, read_tmul, read_tmul, map_smul]
  rw [h, hz]

namespace Data
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℚ V]
    {B : Coalgebra F V} (S : Data B)

/-- The two logarithms in two successive weight-one extractions are symmetric. -/
def TailSymmetry : Prop :=
  ∀ m : ℕ, (exchange (U B m) (RealLog F)).comp
      (((S.step m).rTensor (RealLog F)).comp (S.step (m+1))) =
    ((S.step m).rTensor (RealLog F)).comp (S.step (m+1))

/-- The threefold exterior product at weight three vanishes. -/
def BottomWedge : Prop :=
  (GoncharovKoszul.wedge (RealLog F)).comp
    ((S.base.rTensor (RealLog F)).comp (S.step 0)) = 0

variable (hs : S.TailSymmetry) (hw : S.BottomWedge)
    (i : ℕ) (y : ℝ ⊗[ℚ] B.Letters i)

include hs in
theorem T_adjacent (m r : ℕ) (j : Fin r) :
    (tailPerm (RealLog F) (Equiv.swap j.castSucc j.succ)).lTensor (U B m)
      (S.T i m (r+1) y) = S.T i m (r+1) y := by
  induction r generalizing m with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.succ_last, T_succ, T_succ, map_join, ← LinearMap.rTensor_comp_apply,
        swap_join_last, ← LinearMap.rTensor_comp_apply, hs m]
    · rw [Fin.succ_castSucc, T_succ, swap_join, fixed_rTensor _ _ _ (ih (m+1) k)]

include hw in
theorem T_boundary (r : ℕ) :
    GoncharovKoszul.boundary (RealLog F) r
        (S.base.rTensor _ (S.T i 0 (r+1) y)) = 0 := by
  rw [T_succ, map_join, boundary_join, ← LinearMap.rTensor_comp_apply,
    ← LinearMap.rTensor_comp_apply]
  simp only [LinearMap.comp_assoc, show (GoncharovKoszul.wedge (RealLog F)).comp
    ((S.base.rTensor (RealLog F)).comp (S.step 0)) = 0 from hw,
    LinearMap.rTensor_zero, LinearMap.zero_apply]

include hs hw in
theorem bottom_test (r : ℕ) :
    BottomTest (S.base.rTensor _ (S.T i 0 r y)) := by
  cases r with
  | zero => trivial
  | succ r =>
    refine ⟨fun j => ?_, S.T_boundary hw i y r⟩
    exact fixed_rTensor S.base _ _ (S.T_adjacent hs i y 0 r j)

variable [NumberField F]

include hs in
theorem tail_test (m r : ℕ) (σ : PeriodCriterion.Place F (m+2)) :
    TailTest (read (S.period m) _ (S.T i m r y) σ) := by
  cases r with
  | zero => trivial
  | succ r =>
    intro j
    exact fixed_read (S.period m) σ _ _ (S.T_adjacent hs i y m r j)

include hs hw in
theorem local_tests : LocalTests F i (S.A i y) := by
  constructor
  · intro r hr
    rw [S.A_bottom, if_pos hr]
    exact S.bottom_test hs hw i y _
  · intro r hr
    rw [S.A_bottom, if_neg (not_le.mpr hr)]
  · rintro (j|σ) r hj hsize
    · rcases j with _|⟨m,σ⟩
      · exact False.elim (hj rfl)
      · rw [S.A_lower]
        exact S.tail_test hs i y _ _ _
    · rw [S.A_upper]
      exact S.tail_test hs i y _ _ _
  · rintro (j|σ) r h
    · rcases j with _|⟨m,σ⟩
      · exact S.A_base i y r
      · have ho : i < m.val + r.val := by
          by_contra! hle
          exact h ⟨by simp [GoncharovTensor.base], by rw [weight]; omega⟩
        rw [S.A_lower, S.T_oversize i _ _ ho y, map_zero, Pi.zero_apply]
    · have ho : i < i + r.val := by
        by_contra! hle
        exact h ⟨by simp [GoncharovTensor.base], by rw [weight]; omega⟩
      rw [S.A_upper, S.T_oversize i _ _ ho y, map_zero, Pi.zero_apply]

include hs hw in
theorem range_le_space : LinearMap.range (S.A i) ≤ space F i :=
  (range_le_space_iff_local F i _).mpr (fun x => S.local_tests hs hw i x)

end Data
end GoncharovPeriod

#print axioms GoncharovPeriod.Data.T_adjacent
#print axioms GoncharovPeriod.Data.T_boundary
#print axioms GoncharovPeriod.Data.local_tests
#print axioms GoncharovPeriod.Data.range_le_space
