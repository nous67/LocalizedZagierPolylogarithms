import SliceMollifyActive
import SliceTranslateSolution

/-!
# Approximation for the free product law on a frozen slice

Any assertion valid Lebesgue-a.e. on the surviving support can be
pulled back to the free law. The predicate need not be measurable.
Use this for almost-everywhere convergence of the projected smoothing.
-/
noncomputable section
open MeasureTheory Filter Metric Function NumberField Finset WeightFive.FourierCount
open DirectBox DirectLabels FiniteANOVA SliceShift GlobalSieve PairWeak
open scoped Classical Topology
namespace SliceMollify
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 420

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)} {e : Fin k ↪ Fin m}
    (hZ : P.Z = fun _ => box F) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)

include hZ hp

theorem selected_ae {D : Type} [Fintype D] (b : D → Fin m)
    {q : (D → Coord F) → Prop}
    (hq : ∀ᵐ y ∂volume.restrict (ball (0 : D → Coord F) 1), q y) :
    ∀ᵐ z ∂Measure.pi (fun i => source P (b i)), q (fun i => logs F (z i).val) := by
  let Q := DirectBox.select F P b
  have he : Q.Z = fun _ => box F := funext fun i => congrFun hZ (b i)
  have hp' : ∀ i, ∀ x ∈ interior (Q.Z i), 0 < Q.ρ i x := fun i => hp (b i)
  have hz : ∀ᵐ x ∂Measure.pi Q.μ, q (logAll F x) := by
    rw [ae_interior Q hp',he]
    apply (ae_exp_iff F (fun x => q (logAll F x))).mpr
    rw [← coord_ball] at hq
    letI : BorelSpace (D → Coord F) := Pi.borelSpace
    filter_upwards [hq,ae_restrict_mem (open_coord F).measurableSet] with y hy hy'
    rwa [log_expAll F hy']
  rw [← source_pi Q] at hz
  exact (measurable_embed Q).ae_map_iff.mp hz

theorem free_interior : ∀ᵐ z ∂FreeLaw P e, freeLog z ∈ ball 0 1 :=
  selected_ae hZ hp e (q := fun y => y ∈ ball 0 1) (ae_restrict_mem measurableSet_ball)

theorem active_ae (s : Finset (Fin m)) {q : (Active e s → Coord F) → Prop}
    (hq : ∀ᵐ y ∂volume.restrict (ball (0 : Active e s → Coord F) 1), q y) :
    ∀ᵐ z ∂FreeLaw P e, q (fun j => freeLog z j.val) := by
  let U := fun i => e i ∈ s
  have hr : MeasurePreserving (Continuum.Projection.proj (fun i => ↥(P.Z (e i))) U)
      (FreeLaw P e) (Measure.pi (fun j : Active e s => source P (e j))) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
      (fun i => source P (e i)) U)
  exact hr.quasiMeasurePreserving.ae (selected_ae hZ hp (fun j : Active e s => e j) hq)

theorem free_limit (μ : Measure ↥(shifts G (fixedSet e) (Coord F))) [μ.IsAddHaarMeasure]
    (s : Finset (Fin m)) (hl : fixedSet e ⊆ s) (hn : s.card ≤ N)
    (g : (Active e s → Coord F) → ℝ)
    (hg : ∀ K ⊆ coordOpen F (Active e s), IsCompact K → MemLp g 2 (volume.restrict K))
    {ε : ℕ → ℝ} (hε : ∀ i, 0 < ε i) (ht : Tendsto ε atTop (𝓝 0)) :
    ∀ᵐ z ∂FreeLaw P e, Tendsto (fun r =>
      term e s G μ (ε r) (hε r) g (fun j => freeLog z j.val)) atTop
        (𝓝 (g (fun j => freeLog z j.val))) := by
  rw [coord_ball] at hg
  exact active_ae hZ hp s (term_ae e s G μ hl hn g hg hε ht)

end SliceMollify
#print axioms SliceMollify.free_interior
#print axioms SliceMollify.active_ae
#print axioms SliceMollify.free_limit
