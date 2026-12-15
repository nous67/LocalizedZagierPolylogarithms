import ZagierProjection

/-!
# The same logarithmic representatives under both measures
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
include sol hu hf hP hZ hp in
theorem Solution.log_piece (t : Finset (Fin m)) (hl : fixedSet e ⊆ t)
    (ht : t.card ≤ N) (f : FreeBox P e → ℝ) (hq : MemLp f 2 (FreeLaw P e))
    (hi : ∀ i, e i ∉ t → ∀ z y, f (Function.update z i y) = f z) :
    ∃ g : (Active e t → Coord F) → ℝ,
      (∀ K ⊆ coordOpen F (Active e t), IsCompact K → MemLp g 2 (volume.restrict K)) ∧
      (∀ᵐ z ∂ν, f z = g (fun l => freeLog z l.val)) ∧
      (∀ᵐ z ∂FreeLaw P e, f z = g (fun l => freeLog z l.val)) := by
  let p := proj (fun i => ↥(P.Z (e i))) (fun i => e i ∈ t)
  have hpr : MeasurePreserving p (FreeLaw P e)
      (Measure.pi fun i : Active e t => PairWeak.source P (e i)) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
      (fun i => PairWeak.source P (e i)) (fun i => e i ∈ t))
  obtain ⟨φ,hφ,hm,_⟩ := factor_sq (fun i => e i ∈ t) hi hq
  let Q := DirectBox.select F P (fun l : Active e t => e l)
  have he : Q.Z = fun _ => box F := funext fun l => congrFun hZ (e l)
  have hm₂ : MemLp φ 2 (Measure.pi (PairWeak.source Q)) := by
    convert hm using 2
  obtain ⟨g,_,hg,hk,_⟩ := log_representative F Q he (fun l => hp (e l)) hm₂
  have hpν : Measure.QuasiMeasurePreserving p ν (Measure.pi (PairWeak.source Q)) :=
    ⟨hpr.measurable,sol.active_absolute hu hf hP t hl ht⟩
  rw [hφ]
  exact ⟨g,hk,hpν.ae hg,hpr.quasiMeasurePreserving.ae hg⟩

include sol hu hf hP hZ hp in
theorem Solution.logarithmic (he : (fixedSet e).card ≤ N) {f : FreeBox P e → ℝ}
    (hsmall : SmallField (fun i => PairWeak.source P (e i)) (N - (fixedSet e).card) f) :
    LogSmall P e ν N f := by
  obtain ⟨C,inst,r,hr,ha⟩ := hsmall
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
    sol.log_piece hu hf hZ hp hP (s c) (hl c) (hn c) (r c) (hq c) (hdep c)
  refine ⟨C,inst,s,g,hl,hn,hg,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hv] with z hz
    exact (hr z).trans (Finset.sum_congr rfl fun c _ => hz c)
  · filter_upwards [ae_all_iff.mpr hw] with z hz
    exact (hr z).trans (Finset.sum_congr rfl fun c _ => hz c)

end FiniteANOVA
#print axioms FiniteANOVA.Solution.log_piece
#print axioms FiniteANOVA.Solution.logarithmic
