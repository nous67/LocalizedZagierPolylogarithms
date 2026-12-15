import SupportFreeRep

/-!
# Passing from the flattened equations to smooth independence

Use the point where a coefficient is tested to specify the frozen
values. Every vector in the smaller open ball then comes from a point
of the original free box, with exactly those same frozen values.
-/
noncomputable section
open NumberField DirectBox Metric Finset FiniteANOVA SliceMollify
open SupportInduction ZagierComparison PeriodCriterion
open SlicePeriods (flattenAll flattenAll_ball)
open scoped Classical
namespace SupportFree
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 540
set_option maxRecDepth 4600

variable (F : Type) [Field F] [NumberField F] (i : ℕ) {k : ℕ}
    (e : Fin k ↪ Labels i)
    (u : FreeBox (boxes F i) e → ∀ l, ↥((boxes F i).Z l)) {η : ℝ} (hη : 0 < η)
    (hu : ∀ z l, u z (e l) = z l)
    (hf : ∀ l ∈ fixedSet e, ∀ z y, u z l = u y l)

theorem free_surj {r : ℝ} (hr : r ≤ 1) (x : X F k) (hx : x ∈ ball 0 r) :
    ∃ y : FreeBox (boxes F i) e, freeLog y ∈ ball 0 r ∧ flattenAll F (freeLog y) = x := by
  let b := (flattenAll F).symm x
  have hbx : flattenAll F b = x := (flattenAll F).apply_symm_apply x
  have hb : b ∈ ball 0 r := (flattenAll_ball F _ _).mp (by rwa [hbx])
  have hc (l : Fin k) : b l ∈ cube F :=
    mem_closedBall_zero_iff.mpr ((norm_le_pi_norm b l).trans
      ((mem_ball_zero_iff.mp hb).le.trans hr))
  let y : FreeBox (boxes F i) e := fun l =>
    ⟨localChart F (b l),by
      rw [(boxes_spec F i).1]
      exact Set.mem_image_of_mem _ (hc l)⟩
  have he : freeLog y = b := funext fun l => logs_chart F (hc l)
  exact ⟨y,by rwa [he],by rwa [he]⟩

theorem frozen_mem (z : FreeBox (boxes F i) e) (l : Labels i) :
    fullLog (boxes F i) e u z l ∈ cube F := by
  exact logs_mem F ((congrFun (boxes_spec F i).1 l) ▸ (u z l).property)

include hu hf in
theorem extend_exp (z y : FreeBox (boxes F i) e) :
    expAll F (extend F i e (fullLog (boxes F i) e u z) (flattenAll F (freeLog y))) =
      fill (boxes F i) e u y := by
  refine (congrArg (expAll F) (extend_unique F i e _ _ (fullLog (boxes F i) e u y)
    ?_ ?_)).trans (fullLog_exp (boxes_spec F i).1 u y)
  · intro l hl
    exact congrArg (fun a : ↥((boxes F i).Z l) => logs F a.val) (hf l hl y z)
  · intro l
    rw [fullLog_free hu,SlicePeriods.flattenAll_apply,ContinuousLinearEquiv.symm_apply_apply]

include hu hf in
theorem smooth
    (solve : ∀ v : Labels i → Coord F, (∀ l ∈ fixedSet e, v l ∈ cube F) →
      ∀ r : ℝ, 1/2 < r → r < 1 →
      ∀ g : Index F i → X F k → ℝ, Rep r (i+2-(fixedSet e).card) g →
        (∀ x ∈ ball 0 r, ok F i e v x → ∑ j, w F i e v hη x j * g j x = 0) →
        ∀ x ∈ ball 0 r, ∀ j, g j x = 0) :
    SmoothSlice (boxes F i) (G i) e u (archTest hη F i) := by
  intro ε hε hsix C inst s g hl hn hg h z hz j
  have hr : 1-ε < 1 := by linarith
  have hp : Rep (1-ε) (i+2-(fixedSet e).card) (rows F e s g) :=
    rows_rep F e s g hl hn (fun j a => (hg j a).continuousOn)
  have he := solve (fullLog (boxes F i) e u z) (fun l _ => frozen_mem F i e u z l)
    (1-ε) (by linarith) hr (rows F e s g) hp
  rw [← rows_flatten F e s g j]
  refine he ?_ _ ((flattenAll_ball F _ _).mpr hz) j
  intro x hx
  obtain ⟨y,hy,rfl⟩ := free_surj F i e hr.le x hx
  simpa only [ok,w,extend_exp F i e u hu hf z y,rows_flatten] using h y hy

end SupportFree
#print axioms SupportFree.free_surj
#print axioms SupportFree.extend_exp
#print axioms SupportFree.smooth
