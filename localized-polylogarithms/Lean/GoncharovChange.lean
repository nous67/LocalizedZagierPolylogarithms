import GoncharovLaws
import PairWeakChange

/-!
# Change of variables on the scaled exponential cube

The free coordinates still range over the unit cube. The radial scale
changes only the chart, so the same Haar change of variables gives local
square integrability and almost everywhere equivalence.
-/
noncomputable section
open Filter MeasureTheory Metric NumberField
open DirectBox (Coord Vec combine localChart exponential coordOpen haar_coord haar_vec identify
  change_ae change_integrable open_coord)
open scoped Classical Topology NNReal ENNReal
namespace GoncharovBox
set_option synthInstance.maxHeartbeats 290000
set_option maxHeartbeats 3900000
variable (F : Type) [Field F] [NumberField F] (R : ℝ) (hr : 0 < R)

theorem chart_smooth (x : Coord F) : ContDiffAt ℝ 1 (chart F R hr) x :=
  (DirectBox.chart_smooth F (scale F R hr x)).comp x (scale F R hr).contDiff.contDiffAt

theorem logs_smooth {x : Vec F} (hx : x ∈ box F R hr) :
    ContDiffAt ℝ 1 (logs F R hr) x := by
  have h : x ∈ (localChart F).target := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact (localChart F).map_source (scale_source F R hr hy)
  change ContDiffAt ℝ 1 ((scale F R hr).symm ∘ DirectBox.logs F) x
  apply (scale F R hr).symm.contDiff.contDiffAt.comp x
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

def vecOpen (C : Type) := Set.univ.pi (fun _ : C => interior (box F R hr))
def expAll (u : C → Coord F) := fun i => chart F R hr (u i)
def logAll (x : C → Vec F) := fun i => logs F R hr (x i)

theorem expAll_mem : Set.MapsTo (expAll F R hr) (coordOpen F C) (vecOpen F R hr C) :=
  fun _ hu => Set.mem_univ_pi.mpr fun i =>
    inner F R hr (Set.mem_image_of_mem _ (Set.mem_univ_pi.mp hu i))

theorem logAll_mem : Set.MapsTo (logAll F R hr) (vecOpen F R hr C) (coordOpen F C) :=
  fun _ hx => Set.mem_univ_pi.mpr fun i =>
    inner_logs F R hr (Set.mem_image_of_mem _ (Set.mem_univ_pi.mp hx i))

theorem exp_logAll : Set.LeftInvOn (expAll F R hr) (logAll F R hr) (vecOpen F R hr C) :=
  fun _ hx => funext fun i => chart_logs F R hr (interior_subset (Set.mem_univ_pi.mp hx i))

theorem log_expAll : Set.LeftInvOn (logAll F R hr) (expAll F R hr) (coordOpen F C) :=
  fun _ hu => funext fun i => logs_chart F R hr (ball_subset_closedBall (Set.mem_univ_pi.mp hu i))

variable [Fintype C]

theorem expAll_smooth (u : C → Coord F) : ContDiffAt ℝ 1 (expAll F R hr) u :=
  contDiffAt_pi.mpr fun i => (chart_smooth F R hr (u i)).comp u
    (contDiff_apply ℝ (Coord F) i).contDiffAt

theorem logAll_smooth {x : C → Vec F} (hx : x ∈ vecOpen F R hr C) : ContDiffAt ℝ 1 (logAll F R hr) x :=
  contDiffAt_pi.mpr fun i =>
    (logs_smooth F R hr (interior_subset (Set.mem_univ_pi.mp hx i))).comp x
      (contDiff_apply ℝ (Vec F) i).contDiffAt

theorem open_vec : IsOpen (vecOpen F R hr C) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_interior

theorem ae_exp_iff (q : (C → Vec F) → Prop) :
    (∀ᵐ x ∂volume.restrict (vecOpen F R hr C), q x) ↔
      ∀ᵐ u ∂volume.restrict (coordOpen F C), q (expAll F R hr u) := by
  letI : BorelSpace (C → Coord F) := Pi.borelSpace
  letI := haar_vec F (C := C)
  letI := haar_coord F (C := C)
  have hv : MeasurableSet (vecOpen F R hr C) := (open_vec F R hr).measurableSet
  have hc : MeasurableSet (coordOpen F C) := (open_coord F).measurableSet
  constructor
  · intro hq
    exact change_ae volume volume (identify F C).symm
      (fun x hx => ((logAll_smooth F R hr hx).differentiableAt le_rfl).differentiableWithinAt)
      (expAll_mem F R hr) (log_expAll F R hr) hq hv hc
  · intro hq
    have h := change_ae volume volume (identify F C)
      (fun u _ => ((expAll_smooth F R hr u).differentiableAt le_rfl).differentiableWithinAt)
      (logAll_mem F R hr) (exp_logAll F R hr) hq hc hv
    filter_upwards [h, ae_restrict_mem hv] with x hx hx'
    rwa [exp_logAll F R hr hx'] at hx

theorem expAll_continuous : Continuous (expAll F R hr (C := C)) :=
  continuous_iff_continuousAt.mpr fun x => (expAll_smooth F R hr x).continuousAt

theorem exp_memLp {g : (C → Vec F) → ℝ} (hm : Measurable g)
    (hg : ∀ K ⊆ vecOpen F R hr C, IsCompact K → MemLp g 2 (volume.restrict K))
    (K : Set (C → Coord F)) (hs : K ⊆ coordOpen F C) (hk : IsCompact K) :
    MemLp (g ∘ expAll F R hr) 2 (volume.restrict K) := by
  letI : BorelSpace (C → Coord F) := Pi.borelSpace
  letI := haar_vec F (C := C)
  letI := haar_coord F (C := C)
  apply (memLp_two_iff_integrable_sq
    (hm.comp (expAll_continuous F R hr).measurable).aestronglyMeasurable).mpr
  have hv := hk.image (expAll_continuous F R hr)
  have he : expAll F R hr '' K ⊆ vecOpen F R hr C :=
    (Set.image_mono hs).trans (expAll_mem F R hr).image_subset
  have hi : IntegrableOn (fun x => g x ^ 2) (expAll F R hr '' K) volume :=
    (hg _ he hv).integrable_sq
  have h := change_integrable volume volume (identify F C).symm (open_vec F R hr)
    (fun _ => logAll_smooth F R hr) (exp_logAll F R hr) hv he hi
  exact h.mono_set (fun u hu => ⟨expAll F R hr u, Set.mem_image_of_mem _ hu, log_expAll F R hr (hs hu)⟩)

open PairWeak GlobalSieve WeightFive.FourierCount

/-- Every L² component on the compact probability space has a representative
on the open logarithmic cube, locally in L² for ordinary Lebesgue measure.
The passage to this representative detects precisely zero classes. -/
theorem log_representative (P : Family (Axis F) C) (he : P.Z = fun _ => box F R hr)
    (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    {f : (∀ i, ↥(P.Z i)) → ℝ} (hf : MemLp f 2 (Measure.pi (source P))) :
    ∃ g : (C → Coord F) → ℝ, Measurable g ∧
      f =ᵐ[Measure.pi (source P)] g ∘ logAll F R hr ∘ embed P ∧
      (∀ K ⊆ coordOpen F C, IsCompact K → MemLp g 2 (volume.restrict K)) ∧
      (f =ᵐ[Measure.pi (source P)] 0 ↔ g =ᵐ[volume.restrict (coordOpen F C)] 0) := by
  letI : BorelSpace (C → Coord F) := Pi.borelSpace
  obtain ⟨r,hm,hrep,hk,hz⟩ := representative P hp hf
  have hc : inside P = vecOpen F R hr C := by rw [inside, he, vecOpen]
  rw [hc] at hk hz
  refine ⟨r ∘ expAll F R hr, hm.comp (expAll_continuous F R hr).measurable, ?_, exp_memLp F R hr hm hk, ?_⟩
  · apply hrep.trans
    refine Eventually.of_forall fun x => congrArg r (funext fun i => ?_)
    exact (chart_logs F R hr (show (embed P x) i ∈ box F R hr from
      (congrFun he i) ▸ (x i).property)).symm
  · rw [hz]
    exact ae_exp_iff F R hr (fun x => r x = 0)


end GoncharovBox
#print axioms GoncharovBox.logAll_smooth
#print axioms GoncharovBox.expAll_smooth
#print axioms GoncharovBox.ae_exp_iff
#print axioms GoncharovBox.exp_memLp
#print axioms GoncharovBox.log_representative
