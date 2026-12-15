import PairedPhysical

/-!
# Identifying the limit after a partial prescription

The coefficients of a free block include the product of the fixed
labels. Inserting those labels first gives the same signed vector
before taking any limit. The limit therefore does not depend on which
of the three groups supplied the variable eliminated by integration.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric Real
open scoped Classical Topology
namespace PairedDensity
open GlobalSieve MainData TileScales PairCondition PairedCount HeadGeometry
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 780
set_option maxRecDepth 3800
variable {F : Type} [Field F] [NumberField F] {C : Type*} {ι : Type}
    (P : Family (Axis F) C) (p : Frame ι C) [DecidableEq ι] [Fintype ι]
    {A B D T : Finset ι} {N R n : ℕ}

omit [Fintype ι] in
theorem fixed_block (U : Finset ι) (a : 𝓞 F) (H : ℝ) (v : ι → 𝓞 F)
    (z : ι → FreePairs.Vec F) (h : ∀ i ∈ T, z i = JointPaired.scale H v i) :
    RealShift.embed a * ∏ i ∈ U, TileApprox.chart F (z i) =
      RealShift.coeff H (2 * (U ∩ T).card) (a * ∏ i ∈ U ∩ T, v i) *
      ∏ i, TileApprox.chart F (part (U \ T) z i) := by
  have hd : Disjoint (U ∩ T) (U \ T) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2
  have hu : (U ∩ T) ∪ (U \ T) = U := by
    ext i
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have hs : (∏ i ∈ U, TileApprox.chart F (z i)) =
      (∏ i ∈ U ∩ T, DisplacedPhase.point (H^2) (v i)) *
      ∏ i, TileApprox.chart F (part (U \ T) z i) := by
    calc
      _ = ∏ i ∈ (U ∩ T) ∪ (U \ T), TileApprox.chart F (z i) := by rw [hu]
      _ = _ := by
        rw [prod_union hd]
        refine congrArg₂ (· * ·) (prod_congr rfl ?_) ?_
        · intro i hi
          rw [h i (mem_inter.mp hi).2]
          rfl
        · exact (prod_coe_sort (U \ T) (fun i => TileApprox.chart F (z i))).symm
  rw [hs,DisplacedPhase.point_prod,← mul_assoc,RealShift.coeff,pow_mul]
  unfold RealShift.embed
  rw [map_mul,map_mul,mul_smul_comm]

theorem total_insert (d : Coeff F) (g : Groups A B D R) (T : Finset ι)
    (H : ℝ) (v : ι → 𝓞 F) (x : FreePairs.Output F ↥(A \ T) ↥(B \ T) ↥(D \ T)) :
    total d A B D (glue (JointPaired.scale H v) x.1 x.2.1 x.2.2) =
      JointDelta.signed (DeltaCount.frozen (A ∩ T) (B ∩ T) (D ∩ T) d H v) x := by
  have hf := (g.partition T).frozen (JointPaired.scale H v) x.1 x.2.1 x.2.2
  have hp := (g.partition T).parts (JointPaired.scale H v) x.1 x.2.1 x.2.2
  simp only [Prod.mk.injEq] at hp
  unfold total
  rw [fixed_block A d.a H v _ hf,fixed_block B d.b H v _ hf,fixed_block D d.c H v _ hf,
    hp.1,hp.2.1,hp.2.2]
  rfl

theorem average_insert (d : Coeff F) (g : Groups A B D R) (T : Finset ι)
    (H : ℝ) (v : ι → 𝓞 F) (ψ : (ι → FreePairs.Vec F) → ℝ) :
    average P p d A B D T (JointPaired.scale H v) ψ =
      DeltaCount.average P (A ∩ T) (B ∩ T) (D ∩ T) d
        (cut p (A \ T)) (cut p (B \ T)) (cut p (D \ T))
        (insertTest H (A \ T) (B \ T) (D \ T) v ψ) H v := by
  funext r
  unfold average freeLaw DeltaCount.average JointDelta.ballValue
  simp only [JointDelta.marked,insertTest,total_insert d g T]

variable (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ ν, mixedEmbedding.normAtPlace ν (TileApprox.chart F y) ≠ 0)
  {H M : ℝ} (hH : 0 < H) (v : ι → 𝓞 F)
  (hv : ∀ i ∈ T, v i ≠ 0) (hb : block P p (JointPaired.scale H v))
  (ψ : (ι → FreePairs.Vec F) → ℝ) (hM : 0 ≤ M) (hψ : FullTest P p ψ M)

include h hH hv hb hM hψ

theorem ordered_limit (d : Coeff F) (g : Groups A B D R) (small : T.card < R) :
    Tendsto (average P p d A B D T (JointPaired.scale H v) ψ) (𝓝[>] (0:ℝ))
      (𝓝 (ordered P p H d g small v ψ)) := by
  rw [average_insert P p d g]
  exact DeltaCount.limit P _ _ _ d _ _ _ (ordering g.cardA small)
    (ordering g.cardB small) (ordering g.cardD small) _ H v h hH
    (fun i hi => hv i (mem_inter.mp hi).2)
    (DeltaCount.continuous P _ _ _ _ (insertTest_ok P p _ _ _ hb ψ hM hψ))

theorem reference_limit (d : Coeff F) (g : Groups A B D R) (small : T.card < R) :
    Tendsto (average P p d A B D T (JointPaired.scale H v) ψ) (𝓝[>] (0:ℝ))
      (𝓝 (reference P p H d g small v ψ)) := by
  unfold reference
  split_ifs
  · exact ordered_limit P p h hH v hv hb ψ hM hψ d g small
  · rw [← average_rotate P p d g]
    exact ordered_limit P p h hH v hv hb ψ hM hψ _ g.rotate small
  · rw [← average_rotate P p d g,← average_rotate P p (rotate d) g.rotate]
    exact ordered_limit P p h hH v hv hb ψ hM hψ _ g.rotate.rotate small

end PairedDensity
#print axioms PairedDensity.fixed_block
#print axioms PairedDensity.total_insert
#print axioms PairedDensity.average_insert
#print axioms PairedDensity.ordered_limit
#print axioms PairedDensity.reference_limit
