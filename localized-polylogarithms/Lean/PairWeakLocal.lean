import PairWeakFull

/-!
# Local square integrability for the continuous restriction problem

Square-integrable components on the compact probability spaces admit
Borel representatives on integral-basis coordinates. They are locally
square integrable for Lebesgue measure on the product of interiors.
The probability law and this Lebesgue restriction have identical null
sets there. No regularity of the chosen components is assumed.
-/
noncomputable section
open Finset Filter MeasureTheory Real NumberField WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairWeak
open GlobalSieve FreePairs CellTransport
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 190000

variable {J C : Type*} [Fintype J] [Fintype C] (P : Family J C)

def inside : Set (C → J → ℝ) := Set.univ.pi (fun i => interior (P.Z i))

theorem open_inside : IsOpen (inside P) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_interior

theorem local_integrable (hp : ∀ i, ∀ x ∈ interior (P.Z i), 0 < P.ρ i x)
    {g : (C → J → ℝ) → ℝ} (hg : Integrable g (Measure.pi P.μ)) :
    LocallyIntegrableOn g (inside P) volume := by
  let R := fun x : C → J → ℝ => ∏ i, P.ρ i (x i)
  have hr : Continuous R := continuous_finset_prod _ fun i _ =>
    (P.lip i).continuous.comp (continuous_apply i)
  have hnn : ∀ x, 0 ≤ R x := fun x => prod_nonneg fun i _ => WeightedDensity.nonneg P i _
  have hpos : ∀ x ∈ inside P, 0 < R x :=
    fun x hx => prod_pos fun i _ => hp i _ (Set.mem_univ_pi.mp hx i)
  rw [product_density] at hg
  have hi : Integrable (fun x => g x * R x) volume := by
    have h := (integrable_withDensity_iff hr.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hg
    simpa only [ENNReal.toReal_ofReal (hnn _)] using h
  apply (locallyIntegrableOn_iff (open_inside P).isLocallyClosed).mpr
  intro K hs hk
  have hn : ∀ x ∈ K, R x ≠ 0 := fun x hx => (hpos x (hs hx)).ne'
  refine Integrable.congr (hi.integrableOn.mul_continuousOn (hr.continuousOn.inv₀ hn) hk) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  exact mul_inv_cancel_right₀ (hn x hx) _

variable {F : Type} [Field F] [NumberField F] (Q : Family (Axis F) C)

abbrev embed := joint (fun i => (Subtype.val : ↥(Q.Z i) → Vec F))

theorem measurable_embed : MeasurableEmbedding (embed Q) := by
  letI : ∀ i, CompactSpace ↥(Q.Z i) := fun i => isCompact_iff_compactSpace.mp (Q.compact i)
  have hc : Continuous (embed Q) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  exact (hc.isClosedEmbedding fun x y h => funext fun i => Subtype.ext (congrFun h i)).measurableEmbedding

theorem representative (hp : ∀ i, ∀ x ∈ interior (Q.Z i), 0 < Q.ρ i x)
    {f : (∀ i, ↥(Q.Z i)) → ℝ} (hf : MemLp f 2 (Measure.pi (source Q))) :
    ∃ g : (C → Vec F) → ℝ, Measurable g ∧
      f =ᵐ[Measure.pi (source Q)] g ∘ embed Q ∧
      (∀ K ⊆ inside Q, IsCompact K → MemLp g 2 (volume.restrict K)) ∧
      (f =ᵐ[Measure.pi (source Q)] 0 ↔ g =ᵐ[volume.restrict (inside Q)] 0) := by
  let e := measurable_embed Q
  let u := hf.aestronglyMeasurable.mk f
  let g := Function.extend (embed Q) u (fun _ => (0 : ℝ))
  have hm : Measurable g := e.measurable_extend
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const
  have he : f =ᵐ[Measure.pi (source Q)] g ∘ embed Q := by
    refine hf.aestronglyMeasurable.ae_eq_mk.trans ?_
    exact Eventually.of_forall fun x => (e.injective.extend_apply u (fun _ => (0 : ℝ)) x).symm
  have hg : MemLp g 2 (Measure.pi Q.μ) := by
    rw [← source_pi Q]
    exact e.memLp_map_measure_iff.mpr (hf.ae_eq he)
  refine ⟨g,hm,he,?_,?_⟩
  · intro K hs hk
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    exact (locallyIntegrableOn_iff (open_inside Q).isLocallyClosed).mp
      (local_integrable Q hp hg.integrable_sq) K hs hk
  · have eq : (g =ᵐ[volume.restrict (inside Q)] 0) ↔
        g ∘ embed Q =ᵐ[Measure.pi (source Q)] 0 := by
      change (∀ᵐ x ∂volume.restrict (inside Q), g x = 0) ↔ _
      rw [inside,← ae_interior Q hp, ← source_pi Q]
      exact e.ae_map_iff
    rw [eq]
    exact ⟨fun hz => he.symm.trans hz, fun hz => he.trans hz⟩

end PairWeak
#print axioms PairWeak.local_integrable
#print axioms PairWeak.representative
