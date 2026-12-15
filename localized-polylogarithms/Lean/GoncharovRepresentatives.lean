import GoncharovFree
import ContinuumContinuous
import PairWeakComponent

/-!
# Simultaneous representatives for the scaled product and equation laws

The active projection is absolutely continuous by the tower identity for
the chosen triple. Thus one representative on the logarithmic cube works
for both laws.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups SliceShift SliceMollify FiniteANOVA
open DirectBox (Coord Vec coordOpen)
open scoped Classical Topology ContDiff
namespace GoncharovBox
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 580
set_option maxRecDepth 3700

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ} {d : Coeff F} {R : ℝ} {hr : 0 < R}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)}
    {e : Fin k ↪ Fin m} {h : (fixedSet e).card < 4*N+2}
    {u : FreeBox P e → ∀ i, ↥(P.Z i)} {ν : Measure (FreeBox P e)}
    (sol : Solution P d G e h u ν)
    (hu : ∀ z i, u z (e i) = z i) (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)
    (hZ : P.Z = fun _ => box F R hr) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)

open Continuum.Projection
include sol hu hf hP in
theorem active_absolute (t : Finset (Fin m)) (hl : fixedSet e ⊆ t)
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
  have tw : Tower P d G := fun T ht g hg S hs y hy =>
    G.density_tower T ht P d g hP hg S hs y hy
  let L := fun z => G.density t ht' P d (fun _ => 1) (fill P e u z)
  have hcont : Continuous L :=
    (G.density_continuous t ht' P d _ hP continuousOn_const).comp_continuous
      (fill_closed P e u hu hf x).continuous (fill_mem P e u)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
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
  refine integral_mono (htst _ (hcont.mul (hg.comp cp))) (htst _ (continuous_const.mul (hg.comp cp))) fun z =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (hn _)
  exact (Real.norm_eq_abs _).symm.le.trans (hC z (Set.mem_univ z))


include sol hu hf hP hZ hp in
theorem log_piece (t : Finset (Fin m)) (hl : fixedSet e ⊆ t)
    (ht : t.card ≤ N) (f : FreeBox P e → ℝ) (hq : MemLp f 2 (FreeLaw P e))
    (hi : ∀ i, e i ∉ t → ∀ z y, f (Function.update z i y) = f z) :
    ∃ g : (Active e t → Coord F) → ℝ,
      (∀ K ⊆ coordOpen F (Active e t), IsCompact K → MemLp g 2 (volume.restrict K)) ∧
      (∀ᵐ z ∂ν, f z = g (fun l => freeLog R hr z l.val)) ∧
      (∀ᵐ z ∂FreeLaw P e, f z = g (fun l => freeLog R hr z l.val)) := by
  let p := proj (fun i => ↥(P.Z (e i))) (fun i => e i ∈ t)
  have hpr : MeasurePreserving p (FreeLaw P e)
      (Measure.pi fun i : Active e t => PairWeak.source P (e i)) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
      (fun i => PairWeak.source P (e i)) (fun i => e i ∈ t))
  obtain ⟨φ,hφ,hm,_⟩ := DirectBox.factor_sq (fun i => e i ∈ t) hi hq
  let Q := DirectBox.select F P (fun l : Active e t => e l)
  have he : Q.Z = fun _ => box F R hr := funext fun l => congrFun hZ (e l)
  have hm₂ : MemLp φ 2 (Measure.pi (PairWeak.source Q)) := by
    convert hm using 2
  obtain ⟨g,_,hg,hk,_⟩ := log_representative F R hr Q he (fun l => hp (e l)) hm₂
  have hpν : Measure.QuasiMeasurePreserving p ν (Measure.pi (PairWeak.source Q)) :=
    ⟨hpr.measurable,active_absolute sol hu hf hP t hl ht⟩
  rw [hφ]
  exact ⟨g,hk,hpν.ae hg,hpr.quasiMeasurePreserving.ae hg⟩

include sol hu hf hP hZ hp in
theorem logarithmic (he : (fixedSet e).card ≤ N) {f : FreeBox P e → ℝ}
    (hsmall : SmallField (fun i => PairWeak.source P (e i)) (N - (fixedSet e).card) f) :
    LogSmall R hr P e ν N f := by
  obtain ⟨C,inst,r,hrep,ha⟩ := hsmall
  choose hq t ht hi using ha
  let s := fun c => fixedSet e ∪ (t c).map e
  have hl (c) : fixedSet e ⊆ s c := subset_union_left
  have hn (c) : (s c).card ≤ N := by
    apply le_trans (card_union_le _ _)
    rw [card_map]
    have := ht c
    omega
  have hdep (c) (i) (h : e i ∉ s c) : ∀ z y, r c (Function.update z i y) = r c z :=
    hi c i (fun h' => h (mem_union_right _ (mem_map.mpr ⟨i,h',rfl⟩)))
  choose g hg hv hw using fun c =>
    log_piece sol hu hf hZ hp hP (s c) (hl c) (hn c) (r c) (hq c) (hdep c)
  refine ⟨C,inst,s,g,hl,hn,hg,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hv] with z hz
    exact (hrep z).trans (Finset.sum_congr rfl fun c _ => hz c)
  · filter_upwards [ae_all_iff.mpr hw] with z hz
    exact (hrep z).trans (Finset.sum_congr rfl fun c _ => hz c)


end GoncharovBox
#print axioms GoncharovBox.active_absolute
#print axioms GoncharovBox.log_piece
#print axioms GoncharovBox.logarithmic
