import TileApprox
import FourierCount
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# One common logarithmic box for the midpoint equation

The log coordinates have real entries at real places and a pair of
real entries at every complex place. Use the closed sup cube of
radius one. In particular every angle is in the principal strip,
and every group has target log sum zero at the midpoint.
-/
noncomputable section
open NumberField WeightFive.FourierCount Metric
open NumberField.mixedEmbedding (mixedSpace normAtPlace)
open scoped Classical
namespace DirectBox
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 130000
variable (F : Type) [Field F] [NumberField F]

abbrev RPlace := {v : InfinitePlace F // v.IsReal}
abbrev CPlace := {v : InfinitePlace F // v.IsComplex}
abbrev Coord := (RPlace F → ℝ) × (CPlace F → ℝ × ℝ)
abbrev Vec := Axis F → ℝ

def combine : Coord F ≃L[ℝ] mixedSpace F :=
  (ContinuousLinearEquiv.refl ℝ (RPlace F → ℝ)).prodCongr
    (ContinuousLinearEquiv.piCongrRight (M := fun _ : CPlace F => ℝ × ℝ)
      (N := fun _ => ℂ) (fun _ => Complex.equivRealProdCLM.symm))

def exponential : OpenPartialHomeomorph (mixedSpace F) (mixedSpace F) :=
  (OpenPartialHomeomorph.pi (X := fun _ : RPlace F => ℝ) (Y := fun _ => ℝ)
    (fun _ => Real.expPartialHomeomorph)).prod
  (OpenPartialHomeomorph.pi (X := fun _ : CPlace F => ℂ) (Y := fun _ => ℂ)
    (fun _ => Complex.expPartialHomeomorph))

def localChart : OpenPartialHomeomorph (Coord F) (Vec F) :=
  ((combine F).toHomeomorph.toOpenPartialHomeomorph.trans (exponential F)).trans
    (TileApprox.chart F).symm.toHomeomorph.toOpenPartialHomeomorph

def cube := closedBall (0 : Coord F) 1
def box : Set (Vec F) := localChart F '' cube F
def logs : Vec F → Coord F := (localChart F).symm

theorem cube_source : cube F ⊆ (localChart F).source := by
  intro x hx
  have hm : ‖x‖ ≤ 1 := by simpa only [cube,mem_closedBall,dist_zero_right] using hx
  rw [localChart,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source]
  refine ⟨⟨Set.mem_univ _,?_⟩,Set.mem_univ _⟩
  change combine F x ∈ (exponential F).source
  rw [exponential, OpenPartialHomeomorph.prod_source,OpenPartialHomeomorph.pi_source,
    OpenPartialHomeomorph.pi_source]
  refine ⟨Set.mem_univ_pi.mpr (fun _ => Set.mem_univ _),Set.mem_univ_pi.mpr ?_⟩
  intro i
  have hi : |(x.2 i).2| ≤ 1 := (norm_snd_le (x.2 i)).trans
    ((norm_le_pi_norm _ _).trans ((norm_snd_le x).trans hm))
  change (x.2 i).2 ∈ Set.Ioo (-Real.pi) Real.pi
  exact abs_lt.mp (hi.trans_lt (by linarith [Real.two_le_pi]))

theorem chart_box (x : Coord F) :
    TileApprox.chart F (localChart F x) =
      (fun i => Real.exp (x.1 i),fun i => Complex.exp (Complex.equivRealProdCLM.symm (x.2 i))) :=
  (TileApprox.chart F).apply_symm_apply _

theorem chart_zero : TileApprox.chart F (localChart F 0) = 1 := by
  rw [chart_box]
  ext <;> simp

theorem logs_chart {x : Coord F} (hx : x ∈ cube F) : logs F (localChart F x) = x :=
  (localChart F).left_inv (cube_source F hx)

theorem logs_mem {y : Vec F} (hy : y ∈ box F) : logs F y ∈ cube F := by
  obtain ⟨x,hx,rfl⟩ := hy
  rwa [logs_chart F hx]

theorem chart_logs {y : Vec F} (hy : y ∈ box F) : localChart F (logs F y) = y := by
  obtain ⟨x,hx,rfl⟩ := hy
  rw [logs_chart F hx]

theorem logs_continuous : ContinuousOn (logs F) (box F) := by
  apply (localChart F).symm.continuousOn.mono
  rintro _ ⟨x,hx,rfl⟩
  exact (localChart F).map_source (cube_source F hx)

theorem compact : IsCompact (box F) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((localChart F).continuousOn.mono (cube_source F))

theorem inner : localChart F '' ball 0 1 ⊆ interior (box F) := by
  have ho := (localChart F).isOpen_image_of_subset_source (isOpen_ball (x:=0) (ε:=1))
    (ball_subset_closedBall.trans (cube_source F))
  exact interior_maximal (Set.image_mono ball_subset_closedBall) ho

theorem center : localChart F 0 ∈ interior (box F) :=
  inner F (Set.mem_image_of_mem _ (mem_ball_self zero_lt_one))

theorem nonempty : (interior (box F)).Nonempty := ⟨_,center F⟩

theorem regular : closure (interior (box F)) = box F := by
  refine (compact F).isClosed.closure_interior_subset.antisymm ?_
  have hc : ContinuousOn (localChart F) (closure (ball 0 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact (localChart F).continuousOn.mono (cube_source F)
  have he := hc.image_closure.trans (closure_mono (inner F))
  rw [closure_ball _ one_ne_zero] at he
  exact he

theorem unit : ∀ y ∈ box F, ∀ v, normAtPlace v (TileApprox.chart F y) ≠ 0 := by
  rintro _ ⟨x,_,rfl⟩ v
  rw [chart_box]
  rcases v.isReal_or_isComplex with hr|hc
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hr]
    exact norm_ne_zero_iff.mpr (Real.exp_pos _).ne'
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hc]
    exact norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)

end DirectBox
#print axioms DirectBox.chart_box
#print axioms DirectBox.logs_chart
#print axioms DirectBox.chart_logs
#print axioms DirectBox.logs_continuous
#print axioms DirectBox.compact
#print axioms DirectBox.regular
#print axioms DirectBox.nonempty
#print axioms DirectBox.unit
