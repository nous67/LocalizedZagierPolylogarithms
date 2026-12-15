import GoncharovFiber
import GoncharovFree
import SupportFreeRep

/-!
# Independence of continuous rows in a scaled arithmetic window

Pass to the normalized logarithmic variables of the actual probability
family. The scaled polynomial fiber theorem then annihilates all rows
on the contracted free cube, even for overlapping active supports.
-/
noncomputable section
open NumberField Metric Finset SliceMollify
open DirectBox (Coord cube)
open GoncharovBox
open ZagierComparison (Labels G)
open FiniteANOVA (FreeBox fixedSet fill freeVal)
open SupportInduction
open SlicePeriods (flattenAll flattenAll_ball)
open SupportFree (X extend extend_unique rows rows_flatten rows_rep)
open scoped Classical
namespace GoncharovFiber
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 560
set_option maxRecDepth 3200

variable (F : Type) [Field F] [NumberField F] (i : ℕ)
    (R : ℝ) (hr : 0 < R) (d : MainData.Coeff F)
    (hd : d.TotallyPositive) (hroom : Room F (G i) R hr d)
    {k : ℕ} (e : Fin k ↪ Labels i) {η : ℝ} (hη : 0 < η)
    (he : (fixedSet e).card ≤ i+2)
    (P : GlobalSieve.Family (WeightFive.FourierCount.Axis F) (Labels i))
    (hZ : P.Z = fun _ => box F R hr)
    (u : FreeBox P e → ∀ l, ↥(P.Z l))
    (hu : ∀ z l, u z (e l) = z l)
    (hf : ∀ l ∈ fixedSet e, ∀ z y, u z l = u y l)

include hZ in
theorem free_surj {r : ℝ} (hsmall : r ≤ 1) (x : X F k) (hx : x ∈ ball 0 r) :
    ∃ y : FreeBox P e, freeLog (P := P) (e := e) R hr y ∈ ball 0 r ∧
      flattenAll F (freeLog (P := P) (e := e) R hr y) = x := by
  let b := (flattenAll F).symm x
  have hbx : flattenAll F b = x := (flattenAll F).apply_symm_apply x
  have hb : b ∈ ball 0 r := (flattenAll_ball F _ _).mp (by rwa [hbx])
  have hc (l : Fin k) : b l ∈ cube F :=
    mem_closedBall_zero_iff.mpr ((norm_le_pi_norm b l).trans
      ((mem_ball_zero_iff.mp hb).le.trans hsmall))
  let y : FreeBox P e := fun l =>
    ⟨chart F R hr (b l),by
      rw [hZ]
      exact Set.mem_image_of_mem _ (hc l)⟩
  have hlog : freeLog (P := P) (e := e) R hr y = b := funext fun l => logs_chart F R hr (hc l)
  exact ⟨y,by rwa [hlog],by rwa [hlog]⟩

include hZ in
theorem frozen_mem (z : FreeBox P e) (l : Labels i) :
    fullLog R hr P e u z l ∈ cube F :=
  logs_mem F R hr ((congrFun hZ l) ▸ (u z l).property)

include hZ hu hf in
theorem extend_exp (z y : FreeBox P e) :
    DirectBox.expAll F (scaled F R hr (extend F i e
      (fullLog R hr P e u z) (flattenAll F (freeLog (P := P) (e := e) R hr y)))) =
      fill P e u y := by
  change GoncharovBox.expAll F R hr (extend F i e
    (fullLog R hr P e u z) (flattenAll F (freeLog (P := P) (e := e) R hr y))) = _
  refine (congrArg (GoncharovBox.expAll F R hr) (extend_unique F i e _ _
    (fullLog R hr P e u y) ?_ ?_)).trans (fullLog_exp hZ u y)
  · intro l hl
    exact congrArg (fun a : ↥(P.Z l) => logs F R hr a.val) (hf l hl y z)
  · intro l
    rw [fullLog_free R hr hu,SlicePeriods.flattenAll_apply,ContinuousLinearEquiv.symm_apply_apply]

include hd hroom he hZ hu hf in
theorem continuous_rows (r : ℝ) (hr₁ : 1/2 < r) (hr₂ : r < 1)
    (C : PeriodCriterion.Index F i → Type) [∀ j, Fintype (C j)]
    (s : ∀ j, C j → Finset (Labels i))
    (g : ∀ j a, (Active e (s j a) → Coord F) → ℝ)
    (hl : ∀ j a, fixedSet e ⊆ s j a) (hn : ∀ j a, (s j a).card ≤ i+2)
    (hg : ∀ j a, ContinuousOn (g j a) (ball 0 r))
    (h : ∀ y : FreeBox P e, freeLog (P := P) (e := e) R hr y ∈ ball 0 r →
      (G i).fullEquation d (fill P e u y) = 0 →
      (∑ j, GoncharovFamily.obs F i hη d (fill P e u y) j *
        ∑ a, g j a (fun l => freeLog (P := P) (e := e) R hr y l.val)) = 0)
    (z : FreeBox P e) (hz : freeLog (P := P) (e := e) R hr z ∈ ball 0 r)
    (j : PeriodCriterion.Index F i) :
    (∑ a, g j a (fun l => freeLog (P := P) (e := e) R hr z l.val)) = 0 := by
  have hp : Rep r (i+2-(fixedSet e).card) (rows F e s g) := rows_rep F e s g hl hn hg
  have hh := GoncharovFiber.zero F i R hr d hd hroom e hη he
    (fullLog R hr P e u z) (fun l _ => frozen_mem F i R hr e P hZ u z l)
    r hr₁ hr₂ (rows F e s g) hp
  rw [← rows_flatten F e s g j (freeLog (P := P) (e := e) R hr z)]
  refine hh ?_ (flattenAll F (freeLog (P := P) (e := e) R hr z)) ((flattenAll_ball F _ _).mpr hz) j
  intro x hx
  obtain ⟨y,hy,rfl⟩ := free_surj F i R hr e P hZ hr₂.le x hx
  simpa only [ok,w,extend_exp F i R hr e P hZ u hu hf z y,rows_flatten] using h y hy

include hd hroom he hZ hu hf in
theorem smooth : SmoothSlice R hr P d (G i) e u
    (GoncharovFamily.obs F i hη d) := by
  intro ε hε hsix C inst s g hl hn hg h
  exact continuous_rows F i R hr d hd hroom e hη he P hZ u hu hf
    (1-ε) (by linarith) (by linarith) C s g hl hn (fun j a => (hg j a).continuousOn) h

include hd hroom in
theorem smoothSlices : SmoothSlices R hr (laws F i R hr) d (G i) (GoncharovFamily.obs F i hη d) :=
  fun e he u hu hf => smooth F i R hr d hd hroom e hη he
    (laws F i R hr) (laws_spec F i R hr).1 u hu hf

end GoncharovFiber
#print axioms GoncharovFiber.free_surj
#print axioms GoncharovFiber.extend_exp
#print axioms GoncharovFiber.continuous_rows
#print axioms GoncharovFiber.smooth
#print axioms GoncharovFiber.smoothSlices
