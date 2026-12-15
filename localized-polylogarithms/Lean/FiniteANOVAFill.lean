import FiniteANOVAFrozen
import PairWeakCompact
import DirectRatioDeltaPush

/-!
# The free-label box with frozen coordinates inserted

The filling map is a closed embedding. Its pushforward is the ambient
frozen product, and continuous tests on the free box admit extensions
that are continuous on the full box.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount
open GlobalSieve MainData DirectLabels.Groups HeadGeometry JointPhysical
open scoped Classical Topology
namespace FiniteANOVA
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 210000

variable {k m : ℕ} {F : Type} [Field F] [NumberField F]
  (P : Family (Axis F) (Fin m)) (e : Fin k ↪ Fin m)

abbrev FreeBox := ∀ i, ↥(P.Z (e i))
abbrev FreeLaw := Measure.pi fun i => PairWeak.source P (e i)

def extendFree (g : FreeBox P e → ℝ) (z : Fin m → Vec F) :=
  if h : ∀ i, z (e i) ∈ P.Z (e i) then g (fun i => ⟨z (e i),h i⟩) else 0

theorem extendFree_cont {g : FreeBox P e → ℝ} (hg : Continuous g) :
    ContinuousOn (extendFree P e g) (Set.univ.pi P.Z) := by
  rw [continuousOn_iff_continuous_restrict]
  let v : ↥(Set.univ.pi P.Z) → FreeBox P e :=
    fun z i => ⟨z.val (e i),Set.mem_univ_pi.mp z.property (e i)⟩
  have hv : Continuous v := continuous_pi fun i =>
    ((continuous_apply (e i)).comp continuous_subtype_val).subtype_mk _
  apply (hg.comp hv).congr
  intro z
  simp only [Function.comp_apply,Set.restrict_apply,extendFree,
    dif_pos (fun i => Set.mem_univ_pi.mp z.property (e i))]
  rfl

variable (u : FreeBox P e → ∀ j, ↥(P.Z j))
  (hu : ∀ z i, u z (e i) = z i)
  (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)

def fill (z : FreeBox P e) (j : Fin m) : Vec F := (u z j).val

theorem fill_mem (z : FreeBox P e) : fill P e u z ∈ Set.univ.pi P.Z :=
  Set.mem_univ_pi.mpr fun j => (u z j).property

include hu in
theorem extendFree_fill (g : FreeBox P e → ℝ) (z : FreeBox P e) :
    extendFree P e g (fill P e u z) = g z := by
  rw [extendFree,dif_pos (fun i => Set.mem_univ_pi.mp (fill_mem P e u z) (e i))]
  apply congrArg g
  funext i
  apply Subtype.ext
  simp only [fill,hu]

include hu hf

theorem fill_closed (x : FreeBox P e) : Topology.IsClosedEmbedding (fill P e u) := by
  letI : ∀ j, CompactSpace ↥(P.Z j) := fun j => isCompact_iff_compactSpace.mp (P.compact j)
  have hc := slice_continuous (X:=fun i => ↥(P.Z i)) e u hu hf x
  have h : Continuous (fill P e u) := continuous_pi fun j =>
    continuous_subtype_val.comp ((continuous_apply j).comp hc)
  apply h.isClosedEmbedding
  intro y z he
  funext i
  apply Subtype.ext
  simpa only [fill,hu] using congrFun he (e i)

theorem fill_map (x : FreeBox P e) :
    (FreeLaw P e).map (fill P e u) = frozenLaw (fixedSet e) P (fill P e u x) := by
  let p : (∀ i, ↥(P.Z i)) → Fin m → Vec F := fun z i => (z i).val
  have hp : Measurable p := measurable_pi_iff.mpr fun i =>
    measurable_subtype_coe.comp (measurable_pi_apply i)
  let ν := fun i => if i ∈ fixedSet e then Measure.dirac (u x i) else PairWeak.source P i
  letI : ∀ i, IsProbabilityMeasure (ν i) := by
    intro i
    unfold ν
    split <;> infer_instance
  have hs : (FreeLaw P e).map u = Measure.pi ν :=
    slice_map (X:=fun i => ↥(P.Z i)) e u hu hf (PairWeak.source P) x
  change (FreeLaw P e).map (p ∘ u) = _
  rw [← Measure.map_map hp (slice_measurable (X:=fun i => ↥(P.Z i)) e u hu hf x),hs]
  unfold p frozenLaw
  haveI : ∀ i, SigmaFinite ((ν i).map Subtype.val) := fun _ => inferInstance
  rw [Measure.pi_map_pi (μ:=ν) (f:=fun i => (Subtype.val : ↥(P.Z i) → Vec F))
    (fun _ => measurable_subtype_coe.aemeasurable)]
  apply congrArg Measure.pi
  funext i
  unfold ν
  split
  · exact Measure.map_dirac measurable_subtype_coe _
  · exact PairWeak.source_map P i

end FiniteANOVA
#print axioms FiniteANOVA.extendFree_cont
#print axioms FiniteANOVA.fill_closed
#print axioms FiniteANOVA.fill_map
