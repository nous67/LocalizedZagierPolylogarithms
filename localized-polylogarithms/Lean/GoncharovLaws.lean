import GoncharovSmoothLaw
import GoncharovRoom
import GoncharovGeneration
import FiniteANOVAInjective
import PairWeakFull

/-!
# One smooth probability family for a finite set of coefficient triples

Choose a width before passing to any individual triple or frozen slice.
Every label has the same compact support, smooth probability density and
ambient measure. For the power family this reduces the common law
hypothesis to injectivity on the actual conditional equation measures.
-/
noncomputable section
open NumberField WeightFive.FourierCount GlobalSieve Metric
open DirectBox DirectLabels.Groups GoncharovArithmetic GoncharovFamily
open ZagierComparison (Labels G)
open scoped Classical ContDiff
namespace GoncharovBox
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 4000
variable (F : Type) [Field F] [NumberField F] (i : ℕ) (R : ℝ) (hr : 0 < R)

def chart : OpenPartialHomeomorph (Coord F) (Vec F) :=
  (scale F R hr).toHomeomorph.toOpenPartialHomeomorph.trans (localChart F)

theorem chart_apply (x : Coord F) : chart F R hr x = localChart F (scale F R hr x) := rfl

theorem cube_source : cube F ⊆ (chart F R hr).source := by
  rw [chart,OpenPartialHomeomorph.trans_source]
  exact fun _ hx => ⟨Set.mem_univ _,scale_source F R hr hx⟩

def box := chart F R hr '' cube F
def logs : Vec F → Coord F := (chart F R hr).symm

theorem box_target : box F R hr ⊆ (chart F R hr).target := by
  rintro _ ⟨x,hx,rfl⟩
  exact (chart F R hr).map_source (cube_source F R hr hx)

theorem logs_chart {x : Coord F} (hx : x ∈ cube F) :
    logs F R hr (chart F R hr x) = x :=
  (chart F R hr).left_inv (cube_source F R hr hx)

theorem logs_mem {x : Vec F} (hx : x ∈ box F R hr) : logs F R hr x ∈ cube F := by
  obtain ⟨y,hy,rfl⟩ := hx
  rwa [logs_chart F R hr hy]

theorem chart_logs {x : Vec F} (hx : x ∈ box F R hr) :
    chart F R hr (logs F R hr x) = x :=
  (chart F R hr).right_inv (box_target F R hr hx)

theorem logs_continuous : ContinuousOn (logs F R hr) (box F R hr) :=
  (chart F R hr).symm.continuousOn.mono (box_target F R hr)

theorem compact : IsCompact (box F R hr) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((chart F R hr).continuousOn.mono (cube_source F R hr))

theorem inner : chart F R hr '' ball 0 1 ⊆ interior (box F R hr) := by
  have ho := (chart F R hr).isOpen_image_of_subset_source (isOpen_ball (x:=0) (ε:=1))
    (ball_subset_closedBall.trans (cube_source F R hr))
  exact interior_maximal (Set.image_mono ball_subset_closedBall) ho

theorem inner_logs : logs F R hr '' interior (box F R hr) ⊆ ball 0 1 := by
  have hs : logs F R hr '' interior (box F R hr) ⊆ cube F := by
    rintro _ ⟨x,hx,rfl⟩
    exact logs_mem F R hr (interior_subset hx)
  have ho : IsOpen (logs F R hr '' interior (box F R hr)) :=
    (chart F R hr).symm.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans (box_target F R hr))
  simpa only [cube, interior_closedBall _ one_ne_zero] using interior_maximal hs ho

theorem regular : closure (interior (box F R hr)) = box F R hr := by
  refine (compact F R hr).isClosed.closure_interior_subset.antisymm ?_
  have hc : ContinuousOn (chart F R hr) (closure (ball 0 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact (chart F R hr).continuousOn.mono (cube_source F R hr)
  have he := hc.image_closure.trans (closure_mono (inner F R hr))
  rw [closure_ball _ one_ne_zero] at he
  exact he

theorem nonempty : (interior (box F R hr)).Nonempty :=
  ⟨_,inner F R hr (Set.mem_image_of_mem _ (mem_ball_self zero_lt_one))⟩

theorem unit : ∀ y ∈ box F R hr, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0 := by
  rintro _ ⟨x,_,rfl⟩ v
  rw [chart_apply,chart_box]
  rcases v.isReal_or_isComplex with hv|hv
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hv]
    exact norm_ne_zero_iff.mpr (Real.exp_pos _).ne'
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hv]
    exact norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)

def laws : Family (Axis F) (Labels i) :=
  (smooth_family (Labels i) (box F R hr) (compact F R hr)
    (regular F R hr) (nonempty F R hr)).choose

theorem laws_spec :
    (laws F i R hr).Z = (fun _ => box F R hr) ∧
    (∀ j, (laws F i R hr).Z j ⊆ ((laws F i R hr).μ j).support) ∧
    (∀ j, ∀ x ∈ interior ((laws F i R hr).Z j), 0 < (laws F i R hr).ρ j x) ∧
    (∀ j, ∀ y ∈ (laws F i R hr).Z j, ∀ v,
      mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) := by
  unfold laws
  have h := (smooth_family (Labels i) (box F R hr) (compact F R hr)
    (regular F R hr) (nonempty F R hr)).choose_spec
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  rw [h.1]
  exact fun _ => unit F R hr

theorem laws_smooth :
    (∀ j, ContDiff ℝ ∞ ((laws F i R hr).ρ j)) ∧
    (∀ j k, (laws F i R hr).ρ j = (laws F i R hr).ρ k) ∧
    (∀ j k, (laws F i R hr).μ j = (laws F i R hr).μ k) :=
  (smooth_family (Labels i) (box F R hr) (compact F R hr)
    (regular F R hr) (nonempty F R hr)).choose_spec.2.2.2

theorem laws_support (j : Labels i) :
    ((laws F i R hr).μ j).support = box F R hr := by
  obtain ⟨he,hs,_⟩ := laws_spec F i R hr
  exact ((PairWeak.support_subset _ j).antisymm (hs j)).trans (congrFun he j)

theorem family_room {K : Type*} [Finite K] (D : K → MainData.Coeff F) :
    ∃ (r : ℝ) (h : 0 < r) (P : Family (Axis F) (Labels i)),
      P = laws F i r h ∧
      (∀ j, (P.μ j).support = box F r h) ∧
      (∀ j, ContDiff ℝ ∞ (P.ρ j)) ∧
      (∀ j, ∀ x ∈ interior (P.Z j), 0 < P.ρ j x) ∧
      (∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0) ∧
      ∀ k, Room F (G i) r h (D k) := by
  obtain ⟨r,h,_,hg⟩ := common_room F (G i) (by omega) D
  obtain ⟨_,_,hp,hn⟩ := laws_spec F i r h
  exact ⟨r,h,_,rfl,laws_support F i r h,(laws_smooth F i r h).1,hp,hn,hg⟩

variable (d : MainData.Coeff F)

def width := (common_room F (G i) (by omega) (powers i d)).choose

theorem width_pos : 0 < width F i d :=
  (common_room F (G i) (by omega) (powers i d)).choose_spec.choose

theorem width_room (k : Fin (i+2+1)) :
    Room F (G i) (width F i d) (width_pos F i d) (powers i d k) :=
  (common_room F (G i) (by omega) (powers i d)).choose_spec.choose_spec.2 k

variable {η : ℝ} (hη : 0 < η)

def Independence (r : ℝ) (h : 0 < r) (c : MainData.Coeff F) : Prop :=
  FiniteANOVA.DirectInjective (laws F i r h) c (G i) (obs F i hη c)

theorem positive_of_independence (h : Independence F i hη R hr d) :
    Positive (laws F i R hr) d (G i) (obs F i hη d) := by
  have hn := (laws_spec F i R hr).2.2.2
  obtain ⟨_,hL⟩ := (G i).coeffRatio_lipschitz d (laws F i R hr) hn
  apply FiniteANOVA.PositiveSlices.frozen
  intro k e
  exact FiniteANOVA.DirectInjective.positive (laws F i R hr) d (G i) (obs F i hη d) hn
    (fun j => (PeriodCriterion.archTest_smooth hη F i j).continuous.comp_continuousOn
      hL.continuousOn) h e

theorem common_of_independence (D : Set (MainData.Coeff F))
    (h : ∀ c ∈ D, ∀ k, Independence F i hη (width F i c) (width_pos F i c) (powers i c k)) :
    Goncharov.CommonLaws F i hη D := by
  intro c hc
  obtain ⟨_,hs,_,hn⟩ := laws_spec F i (width F i c) (width_pos F i c)
  exact ⟨_,hn,hs,fun k => positive_of_independence F i _ _ _ hη (h c hc k)⟩

end GoncharovBox
#print axioms GoncharovBox.laws_spec
#print axioms GoncharovBox.laws_smooth
#print axioms GoncharovBox.laws_support
#print axioms GoncharovBox.family_room
#print axioms GoncharovBox.width_room
#print axioms GoncharovBox.positive_of_independence
#print axioms GoncharovBox.common_of_independence
