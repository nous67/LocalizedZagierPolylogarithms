import GoncharovFree
import SliceMollifyLimit

/-!
# Almost everywhere convergence under the scaled free law

The fixed coordinate cube is preserved by the choice of scaled chart.
-/
noncomputable section
open MeasureTheory Filter Metric Function NumberField Finset WeightFive.FourierCount
open DirectBox (Coord coordOpen open_coord)
open SliceMollify DirectLabels FiniteANOVA SliceShift GlobalSieve PairWeak
open scoped Classical Topology
namespace GoncharovBox
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 420

variable {F : Type} [Field F] [NumberField F] {k m N : ℕ} {R : ℝ} {hr : 0 < R}
    {P : Family (Axis F) (Fin m)} {G : Groups (Fin m) (4*N+2)} {e : Fin k ↪ Fin m}
    (hZ : P.Z = fun _ => box F R hr) (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)

include hZ hp

theorem selected_ae {D : Type} [Fintype D] (b : D → Fin m)
    {q : (D → Coord F) → Prop}
    (hq : ∀ᵐ y ∂volume.restrict (ball (0 : D → Coord F) 1), q y) :
    ∀ᵐ z ∂Measure.pi (fun i => source P (b i)), q (fun i => logs F R hr (z i).val) := by
  let Q := DirectBox.select F P b
  have he : Q.Z = fun _ => box F R hr := funext fun i => congrFun hZ (b i)
  have hp' : ∀ i, ∀ x ∈ interior (Q.Z i), 0 < Q.ρ i x := fun i => hp (b i)
  have hz : ∀ᵐ x ∂Measure.pi Q.μ, q (logAll F R hr x) := by
    rw [ae_interior Q hp',he]
    apply (ae_exp_iff F R hr (fun x => q (logAll F R hr x))).mpr
    rw [← coord_ball] at hq
    letI : BorelSpace (D → Coord F) := Pi.borelSpace
    filter_upwards [hq,ae_restrict_mem (open_coord F).measurableSet] with y hy hy'
    rwa [log_expAll F R hr hy']
  rw [← source_pi Q] at hz
  exact (measurable_embed Q).ae_map_iff.mp hz

theorem free_interior : ∀ᵐ z ∂FreeLaw P e, freeLog R hr z ∈ ball 0 1 :=
  selected_ae hZ hp e (q := fun y => y ∈ ball 0 1) (ae_restrict_mem measurableSet_ball)

theorem active_ae (s : Finset (Fin m)) {q : (Active e s → Coord F) → Prop}
    (hq : ∀ᵐ y ∂volume.restrict (ball (0 : Active e s → Coord F) 1), q y) :
    ∀ᵐ z ∂FreeLaw P e, q (fun j => freeLog R hr z j.val) := by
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
      term e s G μ (ε r) (hε r) g (fun j => freeLog R hr z j.val)) atTop
        (𝓝 (g (fun j => freeLog R hr z j.val))) := by
  rw [coord_ball] at hg
  exact active_ae hZ hp s (term_ae e s G μ hl hn g hg hε ht)


end GoncharovBox
#print axioms GoncharovBox.free_interior
#print axioms GoncharovBox.active_ae
#print axioms GoncharovBox.free_limit
