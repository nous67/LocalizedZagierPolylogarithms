import PairedSupportFamily
import PairWeakLogs
import DirectBoxBalance

/-!
# The normalized logarithmic half-box construction

With center one at each place, the product of two half-boxes is the
full DirectBox. Every interior point admits an interior decomposition
by using half its logarithm twice. This gives positive Lipschitz
densities throughout the full open box.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairedSupport
open GlobalSieve TileScales FreePairs PairCondition PairWeak
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [NumberField F] {C ι : Type*}
  (P : Family (Axis F) C) (p : Frame ι C)
open Metric
open DirectBox (Coord localChart cube box logs)

variable (F)

def halfBox := localChart F '' closedBall (0 : Coord F) (1 / 2)

theorem half_sub : halfBox F ⊆ box F :=
  Set.image_mono (closedBall_subset_closedBall (by norm_num))

theorem half_compact : IsCompact (halfBox F) :=
  (isCompact_closedBall _ _).image_of_continuousOn ((localChart F).continuousOn.mono
    ((closedBall_subset_closedBall (by norm_num : (1 : ℝ)/2 ≤ 1)).trans
      (DirectBox.cube_source F)))

theorem half_inner : localChart F '' ball 0 (1/2) ⊆ interior (halfBox F) := by
  have ho := (localChart F).isOpen_image_of_subset_source (isOpen_ball (x:=0) (ε:=1/2))
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 1))).trans
      (DirectBox.cube_source F))
  exact interior_maximal (Set.image_mono ball_subset_closedBall) ho

theorem half_regular : closure (interior (halfBox F)) = halfBox F := by
  refine (half_compact F).isClosed.closure_interior_subset.antisymm ?_
  have hc : ContinuousOn (localChart F) (closure (ball 0 (1/2))) := by
    rw [closure_ball _ (by norm_num : (1:ℝ)/2 ≠ 0)]
    exact (localChart F).continuousOn.mono
      ((closedBall_subset_closedBall (by norm_num : (1:ℝ)/2 ≤ 1)).trans
        (DirectBox.cube_source F))
  have he := hc.image_closure.trans (closure_mono (half_inner F))
  rw [closure_ball _ (by norm_num : (1:ℝ)/2 ≠ 0)] at he
  exact he

theorem pair_chart (x y : Coord F) :
    pair F (localChart F x) (localChart F y) = localChart F (x+y) := by
  rw [pair,← DirectBox.exp_add,ContinuousLinearEquiv.symm_apply_apply]

theorem pair_half (z : Coord F) :
    pair F (localChart F ((1/2:ℝ) • z)) (localChart F ((1/2:ℝ) • z)) = localChart F z := by
  rw [pair_chart,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

theorem pair_half_box :
    Function.uncurry (pair F) '' (halfBox F ×ˢ halfBox F) = box F := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    refine ⟨u+v,?_,(pair_chart F u v).symm⟩
    simp only [cube,mem_closedBall,dist_zero_right] at hu hv ⊢
    exact (norm_add_le u v).trans (by linarith)
  · rintro ⟨u,hu,rfl⟩
    have hm : localChart F ((1/2:ℝ) • u) ∈ halfBox F := by
      refine ⟨_,?_,rfl⟩
      simp only [cube,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs] at hu ⊢
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      linarith
    exact ⟨(_, _),⟨hm,hm⟩,pair_half F u⟩

theorem pair_half_inner {z : FreePairs.Vec F} (hz : z ∈ interior (box F)) :
    ∃ x ∈ interior (halfBox F), pair F x x = z := by
  refine ⟨localChart F ((1/2:ℝ) • logs F z),half_inner F ⟨_,?_,rfl⟩,?_⟩
  · have h := DirectBox.inner_logs F (Set.mem_image_of_mem (logs F) hz)
    simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs] at h ⊢
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith
  · rw [pair_half,DirectBox.chart_logs F (interior_subset hz)]

variable [Fintype C] [Fintype ι]

theorem normalized :
    ∃ (A : Family (Axis F) C) (Q : Family (Axis F) ι),
      A.Z = (fun _ => halfBox F) ∧
      (∀ j, ∀ x ∈ A.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0) ∧
      Q.μ = μ A p ∧ Q.Z = (fun _ => box F) ∧
      ∀ i, ∀ z ∈ interior (Q.Z i), 0 < Q.ρ i z := by
  have he : (interior (halfBox F)).Nonempty :=
    ⟨_,half_inner F (Set.mem_image_of_mem _ (mem_ball_self (by norm_num : (0:ℝ) < 1/2)))⟩
  obtain ⟨A,hZ,hs,hp⟩ := PairWeak.family (fun _ : C => halfBox F)
    (fun _ => half_compact F) (fun _ => half_regular F) (fun _ => he)
  have hu : ∀ j, ∀ x ∈ A.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0 := by
    rw [hZ]
    exact fun _ x hx => DirectBox.unit F x (half_sub F hx)
  obtain ⟨Q,hμ,hreg,hd⟩ := family A p hu
  have hz : Q.Z = (fun _ => box F) := by
    rw [hreg]
    funext i
    rw [region,hZ]
    exact pair_half_box F
  refine ⟨A,Q,hZ,hu,hμ,hz,?_⟩
  rw [hz,hd]
  intro i z h
  obtain ⟨x,hx,rfl⟩ := pair_half_inner F h
  exact positive A p hu i hs (by rw [hZ]; exact interior_subset hx)
    (hp _ _ (by rw [hZ]; exact hx))

end PairedSupport

#print axioms PairedSupport.pair_half_box
#print axioms PairedSupport.pair_half_inner
#print axioms PairedSupport.normalized
