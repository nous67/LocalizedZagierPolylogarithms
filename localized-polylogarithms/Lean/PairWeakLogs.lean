import PairWeakLocal
import DirectBox

/-!
# A differentiable change of variables on the product of open boxes
-/
noncomputable section
open Filter MeasureTheory Metric NumberField
open scoped Classical Topology NNReal ENNReal
namespace DirectBox
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 2500000
variable (F : Type) [Field F] [NumberField F]

theorem box_target : box F ⊆ (localChart F).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact (localChart F).map_source (cube_source F hx)

theorem inner_logs : logs F '' interior (box F) ⊆ ball 0 1 := by
  have hs : logs F '' interior (box F) ⊆ cube F := by
    rintro _ ⟨x,hx,rfl⟩
    exact logs_mem F (interior_subset hx)
  have ho : IsOpen (logs F '' interior (box F)) :=
    (localChart F).symm.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans (box_target F))
  simpa only [cube, interior_closedBall _ one_ne_zero] using interior_maximal hs ho

theorem chart_smooth (x : Coord F) : ContDiffAt ℝ 1 (localChart F) x := by
  change ContDiffAt ℝ 1 ((TileApprox.chart F).symm ∘ fun u : Coord F =>
    (fun i => Real.exp (u.1 i),fun i => Complex.exp (Complex.equivRealProdCLM.symm (u.2 i)))) x
  refine (TileApprox.chart F).symm.contDiff.contDiffAt.comp x
    ((contDiffAt_pi.mpr ?_).prodMk (contDiffAt_pi.mpr ?_))
  · intro i
    exact ((contDiff_apply ℝ ℝ i).contDiffAt.comp x contDiff_fst.contDiffAt).exp
  · intro i
    exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
      ((contDiff_apply ℝ (ℝ × ℝ) i).contDiffAt.comp x contDiff_snd.contDiffAt)).cexp

theorem logs_smooth {x : Vec F} (hx : x ∈ box F) : ContDiffAt ℝ 1 (logs F) x := by
  have h := box_target F hx
  rw [localChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target] at h
  have ht : TileApprox.chart F x ∈ (exponential F).target := h.2.1
  rw [exponential, OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.pi_target,
    OpenPartialHomeomorph.pi_target] at ht
  change ContDiffAt ℝ 1 ((combine F).symm ∘ (fun u : mixedEmbedding.mixedSpace F =>
    (fun i => Real.log (u.1 i),fun i => Complex.log (u.2 i))) ∘ TileApprox.chart F) x
  refine (combine F).symm.contDiff.contDiffAt.comp x
    (ContDiffAt.comp x ?_ (TileApprox.chart F).contDiff.contDiffAt)
  refine (contDiffAt_pi.mpr ?_).prodMk (contDiffAt_pi.mpr ?_)
  · intro i
    have hi : 0 < (TileApprox.chart F x).1 i := Set.mem_univ_pi.mp ht.1 i
    exact ((contDiff_apply ℝ ℝ i).contDiffAt.comp _ contDiff_fst.contDiffAt).log hi.ne'
  · intro i
    have hi : (TileApprox.chart F x).2 i ∈ Complex.slitPlane := Set.mem_univ_pi.mp ht.2 i
    exact ((Complex.contDiffAt_log hi).restrict_scalars ℝ).comp (TileApprox.chart F x)
      (f := fun y : mixedEmbedding.mixedSpace F => y.2 i)
      ((contDiff_apply ℝ ℂ i).contDiffAt.comp _ contDiff_snd.contDiffAt)

variable {C : Type}

def coordOpen (C : Type) := Set.univ.pi (fun _ : C => ball (0 : Coord F) 1)
def vecOpen (C : Type) := Set.univ.pi (fun _ : C => interior (box F))
def expAll (u : C → Coord F) := fun i => localChart F (u i)
def logAll (x : C → Vec F) := fun i => logs F (x i)

theorem expAll_mem : Set.MapsTo (expAll F) (coordOpen F C) (vecOpen F C) :=
  fun _ hu => Set.mem_univ_pi.mpr fun i =>
    inner F (Set.mem_image_of_mem _ (Set.mem_univ_pi.mp hu i))

theorem logAll_mem : Set.MapsTo (logAll F) (vecOpen F C) (coordOpen F C) :=
  fun _ hx => Set.mem_univ_pi.mpr fun i =>
    inner_logs F (Set.mem_image_of_mem _ (Set.mem_univ_pi.mp hx i))

theorem exp_logAll : Set.LeftInvOn (expAll F) (logAll F) (vecOpen F C) :=
  fun _ hx => funext fun i => chart_logs F (interior_subset (Set.mem_univ_pi.mp hx i))

theorem log_expAll : Set.LeftInvOn (logAll F) (expAll F) (coordOpen F C) :=
  fun _ hu => funext fun i => logs_chart F (ball_subset_closedBall (Set.mem_univ_pi.mp hu i))

variable [Fintype C]

theorem expAll_smooth (u : C → Coord F) : ContDiffAt ℝ 1 (expAll F) u :=
  contDiffAt_pi.mpr fun i => (chart_smooth F (u i)).comp u
    (contDiff_apply ℝ (Coord F) i).contDiffAt

theorem logAll_smooth {x : C → Vec F} (hx : x ∈ vecOpen F C) : ContDiffAt ℝ 1 (logAll F) x :=
  contDiffAt_pi.mpr fun i =>
    (logs_smooth F (interior_subset (Set.mem_univ_pi.mp hx i))).comp x
      (contDiff_apply ℝ (Vec F) i).contDiffAt

def identify (C : Type) [Fintype C] : (C → Vec F) ≃L[ℝ] (C → Coord F) :=
  ContinuousLinearEquiv.piCongrRight (M := fun _ : C => Vec F) (N := fun _ => Coord F)
    (fun _ => (TileApprox.chart F).trans (combine F).symm)

theorem haar_coord : Measure.IsAddHaarMeasure (volume : Measure (C → Coord F)) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (Coord F)) := inferInstance
  letI : SigmaFinite (volume : Measure (Coord F)) := inferInstance
  letI : MeasurableAdd (Coord F) := inferInstance
  exact Measure.pi.isAddHaarMeasure (fun _ : C => (volume : Measure (Coord F)))

theorem haar_vec : Measure.IsAddHaarMeasure (volume : Measure (C → Vec F)) :=
  Measure.pi.isAddHaarMeasure (fun _ : C => (volume : Measure (Vec F)))

end DirectBox
#print axioms DirectBox.logAll_smooth
#print axioms DirectBox.expAll_smooth
