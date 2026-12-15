import PairWeakPartition
import KernelAssembly

/-!
# Direct transport of elementary samples

A version of the transport theorem for constructions retaining one
elementary factor per label. The common scale and every cylinder use
the original elementary weights. No cell decomposition or transport
hypothesis remains.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairWeak
open GlobalSieve TileScales FreePairs CellTransport
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C]
  (P : Family (Axis F) C) {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

abbrev atPoint (S : ℕ → C → Finset (𝓞 F)) (t : ℕ) (i : C) (a : ↥(S t i)) :=
  scale (height t) a.val

private theorem direct_cells (G : ArcLaws.System F P S w)
    (i : C) {B : Type*} [Finite B] [DecidableEq B] (c : Vec F → B)
    (pos : ∀ j, 0 < (P.μ i).real {z | c z = j})
    (bdry : ∀ j, P.μ i (frontier {z | c z = j}) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ j,
      0 < cellMass (c ∘ atPoint S t i) (fun a => w t i a.val) j ∧
      |cellMass (c ∘ atPoint S t i) (fun a => w t i a.val) j /
        (P.μ i).real {z | c z = j} - 1| ≤ δ := by
  have h := eventually_cells _ _ (elementary P G i) c pos bdry hδ
  filter_upwards [h,G.sieve 0 0 le_rfl le_rfl] with t ht hG
  intro j
  have he : cellMass (c ∘ atPoint S t i) (fun a => w t i a.val) j =
      (law (S t i) (w t i) (scale (height t)) : Measure (Vec F)).real {z | c z = j} := by
    refine Eq.trans ?_ (law_apply _ _ _ {z | c z = j}
      (fun x hx => (hG.1.atom i x hx).1.le) (hG.1.total i)).symm
    rw [cellMass,sum_filter,sum_filter,← sum_coe_sort (S t i)]
    refine sum_congr rfl fun z hz => ?_
    simp [atPoint]
  rw [he]
  exact ht j

variable [DecidableEq C] [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]

theorem direct_transport (G : ArcLaws.System F P S w)
    (hs : ∀ j, P.Z j ⊆ (P.μ j).support) {ρ ε : ℝ} (hp : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ T : ∀ i, Vec F → ↥(S t i),
      (∀ i, Measurable (T i)) ∧
      (∀ i, ∀ z ∈ P.Z i, dist (atPoint S t i (T i z)) z ≤ ρ) ∧
      Measurable (joint T) ∧
      (∀ y, 0 < ((Measure.pi P.μ).map (joint T)).real {y}) ∧
      ∀ (s : Finset C) (y : ∀ i, ↥(S t i)),
        |(∏ i ∈ s, w t i (y i).val) /
          ((Measure.pi P.μ).map (joint T)).real (cylinder s y) - 1| ≤ ε := by
  letI := P.prob
  letI := atomless P
  have hk (i) : IsCompact (P.μ i).support := by rw [support_eq P hs]; exact P.compact i
  choose s c hc pos bdry diam using fun i => partition (P.μ i) (hk i) hp
  simp only [support_eq P hs] at diam
  obtain ⟨δ,hδ,hsmall⟩ := small_product_error (Fintype.card C) he
  have good := eventually_all.mpr fun i => direct_cells P G i (c i) (pos i) (bdry i) hδ
  filter_upwards [good,G.sieve 0 0 le_rfl le_rfl] with t ht hg
  choose T hT hcell hval hpos hratio using fun i =>
    corrected_transport (P.μ i) (c i) (hc i) (c i ∘ atPoint S t i) (fun a => w t i a.val)
      (fun a => (hg.1.atom i _ a.property).1) (pos i) (fun j => (ht i j).1)
  refine ⟨T,hT,?_,joint_measurable T hT,?_,?_⟩
  · intro i z hz
    exact diam i _ (hg.1.valid i _ (T i z).property).2.2 z hz (hcell i z)
  · intro y
    rw [joint_atom _ T hT]
    exact prod_pos fun i _ => hpos i _
  · intro u y
    rw [joint_cylinder _ T hT, ← prod_div_distrib]
    refine le_trans (product_error hδ.le _ ?_ u) (le_trans ?_ hsmall)
    · intro i
      rw [hratio]
      exact (ht i _).2
    · exact sub_le_sub (pow_le_pow_right₀ (by linarith) (card_le_univ u)) le_rfl

end PairWeak
#print axioms PairWeak.direct_transport
