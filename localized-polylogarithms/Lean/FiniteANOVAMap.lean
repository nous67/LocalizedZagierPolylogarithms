import Mathlib

/-!
# The reference law for a frozen slice

Filling the omitted slots with prescribed values pushes the product
on the surviving labels to the original product with Dirac laws at
the omitted labels. No arbitrary extension of the densities is involved.
-/
noncomputable section
open Finset MeasureTheory
namespace FiniteANOVA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] {X : B → Type*}
    (e : A ↪ B)
    (u : (∀ j, X (e j)) → (∀ j, X j))
    (hu : ∀ z i, u z (e i) = z i)
    (hf : ∀ j ∈ (univ \ univ.map e), ∀ z y, u z j = u y j)

include hu hf

theorem slice_continuous [∀ i, TopologicalSpace (X i)] (x : ∀ i, X (e i)) :
    Continuous u := by
  apply continuous_pi
  intro j
  by_cases hj : j ∈ univ.map e
  · obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    simp only [hu]
    exact continuous_apply i
  · have he : (fun z => u z j) = (fun _ => u x j) :=
      funext fun z => hf j (mem_sdiff.mpr ⟨mem_univ _,hj⟩) z x
    rw [he]
    exact continuous_const

variable [∀ i, MeasurableSpace (X i)]

theorem slice_measurable (x : ∀ i, X (e i)) : Measurable u := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j ∈ univ.map e
  · obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    simp only [hu]
    exact measurable_pi_apply i
  · have he : (fun z => u z j) = (fun _ => u x j) :=
      funext fun z => hf j (mem_sdiff.mpr ⟨mem_univ _,hj⟩) z x
    rw [he]
    exact measurable_const

variable (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

theorem slice_map (x : ∀ i, X (e i)) :
    (Measure.pi (fun i => μ (e i))).map u =
      Measure.pi (fun j => if j ∈ (univ \ univ.map e) then Measure.dirac (u x j) else μ j) := by
  let ν := fun j => if j ∈ (univ \ univ.map e) then Measure.dirac (u x j) else μ j
  haveI : ∀ j, IsProbabilityMeasure (ν j) := by
    intro j
    dsimp only [ν]
    split <;> infer_instance
  change _ = Measure.pi ν
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (slice_measurable e u hu hf x) (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ j ∈ (univ \ univ.map e), u x j ∈ s j
  · have he : u ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => s (e i)) := by
      ext z
      rw [Set.mem_preimage,Set.mem_univ_pi,Set.mem_univ_pi]
      refine ⟨fun hz i => by simpa only [hu] using hz (e i), ?_⟩
      intro hz j
      by_cases hj : j ∈ univ.map e
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hj
        rw [hu]; exact hz i
      · have hf' : j ∈ (univ \ univ.map e) := mem_sdiff.mpr ⟨mem_univ _,hj⟩
        rw [hf j hf' z x]
        exact h j hf'
    rw [he,Measure.pi_pi]
    have hf' : (∏ j ∈ (univ \ univ.map e), ν j (s j)) = 1 := by
      refine prod_eq_one fun j hj => ?_
      simp only [ν,if_pos hj, Measure.dirac_apply' _ (hs j), Set.indicator_of_mem (h j hj),Pi.one_apply]
    rw [← prod_sdiff (f := fun j => ν j (s j)) (subset_univ (univ.map e)),hf',one_mul,prod_map]
    refine prod_congr rfl fun i _ => ?_
    rw [show ν (e i) = μ (e i) from if_neg (fun h => (mem_sdiff.mp h).2 (mem_map.mpr ⟨i,mem_univ _,rfl⟩))]
  · push Not at h
    obtain ⟨j,hj,hn⟩ := h
    have he : u ⁻¹' Set.univ.pi s = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => hn ?_
      rw [hf j hj x z]
      exact Set.mem_univ_pi.mp hz j
    rw [he, measure_empty]
    symm
    refine prod_eq_zero (mem_univ j) ?_
    simp only [ν,if_pos hj,Measure.dirac_apply' _ (hs j),Set.indicator_of_notMem hn]

end FiniteANOVA
#print axioms FiniteANOVA.slice_continuous
#print axioms FiniteANOVA.slice_map
