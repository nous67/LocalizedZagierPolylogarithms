import CoeffBound
import FrozenSize

/-!
# Compactness of all head multipliers

A frozen product is rescaled by its own degree. The remaining continuous
tail factors can then be included in the same compact family. Inserting
ones avoids any choice of a common ordering of the frozen coordinates.
-/
noncomputable section
open NumberField Finset Real Filter MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace)
open scoped Classical
namespace HeadCompact
open MainData GlobalSieve CenterFamily TileScales DisplacedPhase
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000

variable (F : Type) [Field F] [NumberField F] {C : Type*} [Fintype C]
    (P : Family (Axis F) C)
    {S : ℕ → C → Finset (𝓞 F)} {w : ℕ → C → 𝓞 F → ℝ}
    (h : ∀ i : C, ∀ y ∈ P.Z i, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hg : FrozenLaws.Good F P S w)

include h hg

theorem uniform {a : 𝓞 F} (ha : a ≠ 0) (k : ℕ) :
    ∃ Z : Set (mixedSpace F), IsCompact Z ∧
      (∀ z ∈ Z, ∀ v, mixedEmbedding.normAtPlace v z ≠ 0) ∧
      ∀ᶠ t : ℕ in atTop, ∀ (T : Finset C) (u : C → 𝓞 F), (∀ j ∈ T, u j ∈ S t j) →
      ∀ (j : Fin k → C) (v : Fin k → Axis F → ℝ), (∀ l, v l ∈ P.Z (j l)) →
      RealShift.coeff (height t) T.card (freeze a T u) * ∏ l, TileApprox.chart F (v l) ∈ Z := by
  let K : Set (mixedSpace F) := insert 1 (⋃ i, TileApprox.chart F '' P.Z i)
  have hk : IsCompact K := (isCompact_iUnion fun i =>
    (P.compact i).image (TileApprox.chart F).continuous).insert _
  have hn : ∀ z ∈ K, ∀ v, mixedEmbedding.normAtPlace v z ≠ 0 := by
    intro z hz v
    rcases hz with rfl|hz
    · rw [map_one]; exact one_ne_zero
    · obtain ⟨i,y,hy,rfl⟩ := Set.mem_iUnion.mp hz
      exact h i y hy v
  let D : Set (C ⊕ Fin k → mixedSpace F) := Set.univ.pi fun _ => K
  let f : (C ⊕ Fin k → mixedSpace F) → mixedSpace F :=
    fun z => RealShift.embed a * (∏ i : C, z (.inl i)) * ∏ l : Fin k, z (.inr l)
  have hc : Continuous f := by
    unfold f
    fun_prop
  refine ⟨f '' D,(isCompact_univ_pi (fun _ => hk)).image hc,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩ v
    have he : mixedEmbedding.normAtPlace v (RealShift.embed a) ≠ 0 := by
      rw [RealShift.embed,mixedEmbedding.normAtPlace_apply,← InfinitePlace.norm_embedding_eq]
      exact norm_ne_zero_iff.mpr ((map_ne_zero v.embedding).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ha))
    unfold f
    rw [map_mul,map_mul,map_prod,map_prod]
    exact mul_ne_zero (mul_ne_zero he (prod_ne_zero_iff.mpr fun _ _ =>
      hn _ (Set.mem_univ_pi.mp hz _) v)) (prod_ne_zero_iff.mpr fun _ _ =>
        hn _ (Set.mem_univ_pi.mp hz _) v)
  filter_upwards [hg 0 0 le_rfl le_rfl] with t ht T u hu j v hv
  let z := Sum.elim (fun i => if i ∈ T then point (height t) (u i) else 1)
    (fun l => TileApprox.chart F (v l))
  refine ⟨z,Set.mem_univ_pi.mpr ?_,?_⟩
  · rintro (i|l)
    · by_cases hi : i ∈ T
      · simp only [z,Sum.elim_inl,if_pos hi]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,_,(ht.1.valid i _ (hu i hi)).2.2,rfl⟩)
      · simp only [z,Sum.elim_inl,if_neg hi]; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j l,_,hv l,rfl⟩)
  · rw [CoeffBound.factor]
    simp only [f,z,Sum.elim_inl,Sum.elim_inr,← Finset.prod_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter]

end HeadCompact
#print axioms HeadCompact.uniform
