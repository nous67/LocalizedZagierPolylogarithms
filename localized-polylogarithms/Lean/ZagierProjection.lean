import ZagierWindow
import ContinuumContinuous
import PairWeakComponent

/-!
# Active projections on the midpoint equation
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups DirectBox SliceShift SliceMollify
open scoped Classical Topology ContDiff
namespace FiniteANOVA
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 580
set_option maxRecDepth 3700

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P (Midpoint.coeff F) G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)

open Continuum.Projection
include sol hu hf hP in
theorem Solution.active_absolute (t : Finset (Fin m)) (hl : fixedSet e ⊆ t)
    (ht : t.card ≤ N) :
    let p := proj (fun i => ↥(P.Z (e i))) (fun i => e i ∈ t)
    ν.map p ≪ Measure.pi (fun i : Active e t => PairWeak.source P (e i)) := by
  intro p
  letI : ∀ j, CompactSpace ↥(P.Z j) := fun j => isCompact_iff_compactSpace.mp (P.compact j)
  letI : IsFiniteMeasure ν := sol.finite
  have hpr : MeasurePreserving p (FreeLaw P e)
      (Measure.pi fun i : Active e t => PairWeak.source P (e i)) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
      (fun i => PairWeak.source P (e i)) (fun i => e i ∈ t))
  rw [← hpr.map_eq]
  obtain ⟨x,_⟩ := (show ∀ᵐ _ ∂FreeLaw P e, True from Eventually.of_forall (fun _ => trivial)).exists
  have ht' : t.card < 4*N+2 := by omega
  let d := Midpoint.coeff F
  have tw : Tower P d G := fun T ht g hg S hs y hy =>
    G.density_tower T ht P d g hP hg S hs y hy
  let R := fun z => G.density t ht' P d (fun _ => 1) (fill P e u z)
  have hr : Continuous R :=
    (G.density_continuous t ht' P d _ hP continuousOn_const).comp_continuous
      (fill_closed P e u hu hf x).continuous (fill_mem P e u)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuousOn
  apply Continuum.Projection.ac hpr.measurable (C := C)
  intro g hg hn
  have cp : Continuous p := continuous_pi fun l => continuous_apply l.val
  have hi : ∀ i, e i ∉ t → ∀ z y, (g ∘ p) (Function.update z i y) = (g ∘ p) z := by
    intro i hi z y
    apply congrArg g
    funext l
    change (Function.update z i y) l.val = z l.val
    rw [Function.update_of_ne (show l.val ≠ i from fun he => hi (he ▸ l.property))]
  have heq := Solution.project P d G e h u hu hf tw x sol t ht' hl
    (fun _ => 1) continuousOn_const (g ∘ p) (hg.comp cp) hi
  simp only [one_mul,Function.comp_apply] at heq
  rw [heq,← integral_const_mul]
  have htst (f : FreeBox P e → ℝ) (hc : Continuous f) : Integrable f (FreeLaw P e) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono (htst _ (hr.mul (hg.comp cp))) (htst _ (continuous_const.mul (hg.comp cp))) fun z =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (hn _)
  exact (Real.norm_eq_abs _).symm.le.trans (hC z (Set.mem_univ z))

end FiniteANOVA
#print axioms FiniteANOVA.Solution.active_absolute
