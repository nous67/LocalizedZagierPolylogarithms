import PairWeak
import CellTransport
import HeadGeometry

/-!
# Transport of the paired atoms

The source is the pushforward of a pair of elementary laws by multiplication.
It is atomless, since the first factor acts invertibly almost surely. We
only require cells to have small diameter on the compact set of possible
products. This yields a displacement bound there and positive transported
mass on every tuple, with a uniform relative bound on every cylinder.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory Real WeightFive.FourierCount
open scoped Classical Topology NNReal ENNReal
namespace PairWeak
open GlobalSieve TileScales FreePairs PairCondition CellTransport
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {C ι : Type*}
  (P : Family (Axis F) C) (p : Frame ι C) (i : ι)

def region : Set (Vec F) :=
  Function.uncurry (pair F) '' (P.Z (p.left i) ×ˢ P.Z (p.right i))

theorem compact_region : IsCompact (region P p i) :=
  ((P.compact _).prod (P.compact _)).image (continuous_pair F)

theorem ae_region : ∀ᵐ z ∂(limitLaw P p i : Measure (Vec F)), z ∈ region P p i := by
  rw [limitLaw_eq]
  apply (ae_map_iff (continuous_pair F).measurable.aemeasurable
    (compact_region P p i).measurableSet).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (GridIntegral.ae_support P (p.left i)),
    Measure.quasiMeasurePreserving_snd.ae (GridIntegral.ae_support P (p.right i))] with x hx hy
  exact ⟨x,⟨hx,hy⟩,rfl⟩

theorem atomless (j : C) : NoAtoms (P.μ j) := by
  letI := P.prob j
  constructor
  intro z
  rw [← measureReal_eq_zero_iff,P.density j _ (measurableSet_singleton z)]
  exact setIntegral_measure_zero _ (measure_singleton _)

theorem injective_pair (x : Vec F)
    (hx : ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0) :
    Function.Injective (pair F x) := by
  intro y z he
  have hh := (TileApprox.chart F).symm.injective he
  have eq := congrArg (HeadGeometry.reciprocal (TileApprox.chart F x) * ·) hh
  dsimp only at eq
  rw [← mul_assoc, ← mul_assoc, HeadGeometry.reciprocal_mul hx,one_mul,one_mul] at eq
  exact (TileApprox.chart F).injective eq

theorem atomless_limit
    (hu : ∀ j, ∀ x ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0) :
    NoAtoms (limitLaw P p i : Measure (Vec F)) := by
  letI := P.prob (p.right i)
  letI := atomless P (p.right i)
  constructor
  intro z
  rw [limitLaw_eq, Measure.map_apply (continuous_pair F).measurable (measurableSet_singleton _),
    Measure.prod_apply ((continuous_pair F).measurable (measurableSet_singleton _))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [GridIntegral.ae_support P (p.left i)] with x hx
  exact ((Set.subsingleton_singleton (a := z)).preimage
    (injective_pair x (hu _ x hx))).measure_zero _

variable {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}

abbrev μ := (limitLaw P p i : Measure (Vec F))
abbrev Choice (U : C → Finset (𝓞 F)) := ↥(p.values U i)
abbrev point (S : ℕ → C → Finset (𝓞 F)) (t : ℕ) (a : Choice p i (S t)) :=
  scale ((height t)^2) a.val
abbrev weight (S : ℕ → C → Finset (𝓞 F)) (w : ℕ → C → 𝓞 F → ℝ)
    (t : ℕ) (a : Choice p i (S t)) := p.marginal (S t) (w t) i a.val

theorem in_region {U : C → Finset (𝓞 F)} {H : ℝ}
    (hU : ∀ j, ∀ x ∈ U j, scale H x ∈ P.Z j) (a : Choice p i U) :
    scale (H^2) a.val ∈ region P p i := by
  obtain ⟨x,hx,y,hy,he⟩ := (p.mem_values U i a.val).mp a.property
  exact ⟨(scale H x,scale H y), ⟨hU _ _ hx,hU _ _ hy⟩,
    (pair_scaled F H x y).trans (congrArg (scale (H^2)) he)⟩

variable [Fintype C]

theorem cells (G : ArcLaws.System F P S w)
    {B : Type*} [Finite B] [DecidableEq B] (c : Vec F → B)
    (pos : ∀ j, 0 < (μ P p i).real {z | c z = j})
    (bdry : ∀ j, μ P p i (frontier {z | c z = j}) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ j,
      0 < cellMass (c ∘ point p i S t) (weight p i S w t) j ∧
      |cellMass (c ∘ point p i S t) (weight p i S w t) j /
        (μ P p i).real {z | c z = j} - 1| ≤ δ := by
  rw [eventually_all]
  intro j
  have hc : Tendsto (fun t => cellMass (c ∘ point p i S t) (weight p i S w t) j) atTop
      (𝓝 ((μ P p i).real {z | c z = j})) := by
    apply (cell P p i G _ (bdry j)).congr'
    refine Eventually.of_forall fun t => ?_
    dsimp only [cellMass]
    rw [sum_filter,sum_filter,← sum_coe_sort (p.values (S t) i)]
    refine sum_congr rfl fun z hz => ?_
    simp [point,weight]
  have hu := ((hc.div_const ((μ P p i).real {z | c z = j})).sub
    (tendsto_const_nhds (x := 1))).abs
  rw [div_self (pos j).ne',sub_self,abs_zero] at hu
  filter_upwards [hc.eventually_const_lt (pos j),hu.eventually_lt_const hδ] with t ht he
  exact ⟨ht,he.le⟩


section Product
variable [Fintype ι] [DecidableEq ι] [MeasurableSpace (𝓞 F)] [MeasurableSingletonClass (𝓞 F)]

/-- Transport from the continuous law to the actual finite paired supports.
All cylinder masses, even those with tiny target mass, have small relative
error. Bounds on displacement are only imposed on the support. -/
theorem transport (G : ArcLaws.System F P S w)
    (hu : ∀ j, ∀ x ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F x) ≠ 0)
    {B : ι → Type*} [∀ i, Finite (B i)] [∀ i, DecidableEq (B i)]
    (c : ∀ i, Vec F → B i) (hc : ∀ i j, MeasurableSet {z | c i z = j})
    (pos : ∀ i j, 0 < (μ P p i).real {z | c i z = j})
    (bdry : ∀ i j, μ P p i (frontier {z | c i z = j}) = 0)
    {ρ ε : ℝ} (diam : ∀ i x, x ∈ region P p i → ∀ y, y ∈ region P p i →
      c i x = c i y → dist x y ≤ ρ) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ T : ∀ i, Vec F → Choice p i (S t),
      (∀ i, Measurable (T i)) ∧
      (∀ i, ∀ z ∈ region P p i, dist (point p i S t (T i z)) z ≤ ρ) ∧
      Measurable (joint T) ∧
      (∀ y, 0 < ((Measure.pi (μ P p)).map (joint T)).real {y}) ∧
      ∀ (s : Finset ι) (y : ∀ i, Choice p i (S t)),
        |(∏ i ∈ s, weight p i S w t (y i)) /
          ((Measure.pi (μ P p)).map (joint T)).real (cylinder s y) - 1| ≤ ε := by
  letI : ∀ i, NoAtoms (μ P p i) := fun i => atomless_limit P p i hu
  obtain ⟨δ,hδ,hsmall⟩ := small_product_error (Fintype.card ι) he
  have good := eventually_all.mpr fun i => cells P p i G (c i) (pos i) (bdry i) hδ
  filter_upwards [good,G.sieve 0 0 le_rfl le_rfl] with t ht hg
  have hw (i) (a : Choice p i (S t)) : 0 < weight p i S w t a :=
    p.marginal_pos _ _ (fun j z hz => (hg.1.atom j z hz).1) i _ a.property
  choose T hT hcell hval hpos hratio using fun i =>
    corrected_transport (μ P p i) (c i) (hc i) (c i ∘ point p i S t) (weight p i S w t)
      (hw i) (pos i) (fun j => (ht i j).1)
  refine ⟨T,hT,?_,joint_measurable T hT,?_,?_⟩
  · intro i z hz
    apply diam i _ _ z hz (hcell i z)
    exact in_region P p i (fun j x hx => (hg.1.valid j x hx).2.2) (T i z)
  · intro y
    rw [joint_atom _ T hT]
    exact prod_pos fun i _ => hpos i _
  · intro s y
    rw [joint_cylinder _ T hT, ← prod_div_distrib]
    refine le_trans (product_error hδ.le _ ?_ s) (le_trans ?_ hsmall)
    · intro i
      rw [hratio]
      exact (ht i _).2
    · exact sub_le_sub (pow_le_pow_right₀ (by linarith) (card_le_univ s)) le_rfl

end Product
end PairWeak
#print axioms PairWeak.ae_region
#print axioms PairWeak.atomless_limit
#print axioms PairWeak.cells
#print axioms PairWeak.transport
