import GoncharovHomologyBar

/-!
# Testing the primitive bound on finite rational chains

In degree 2n−1 every cycle is to be written as a sum of the chosen
place cycles, a stabilized cycle and a boundary. A cocycle with values
in formal correlators vanishes on stabilized cycles. Its finite cycle
values must cover the weight-n classes killed by the full cut. The tests
are separate arithmetic inputs, with no dimension or period hypothesis.
-/

noncomputable section
open scoped Classical
open PeriodCriterion
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 880
set_option maxRecDepth 3900

namespace GoncharovHomology
variable (F : Type) [Field F] [NumberField F] (n : ℕ)

abbrev OldBar := Bar (Small F n) (2*n-1)
abbrev NewBar := Bar (Large F n) (2*n-1)

/-- The generators and every equality are expressed before quotienting by
boundaries. The final summand ranges over all rational boundaries. -/
def PlaceChains : Prop :=
  ∃ s : Place F n → NewBar F n,
    (∀ σ, down (Large F n) (2*n-1) (s σ) = 0) ∧
    ∀ c : NewBar F n, down (Large F n) (2*n-1) c = 0 →
      ∃ (a : Place F n → ℚ) (w : OldBar F n) (v : Bar (Large F n) (2*n-1+1)),
        down (Small F n) (2*n-1) w = 0 ∧
        c = (∑ σ, a σ • s σ) + push (block F n) (2*n-1) w +
          boundary (Large F n) (2*n-1) v

theorem borelYang_of_chains (h : PlaceChains F n) : BorelYang F n := by
  obtain ⟨s,hs,ht⟩ := h
  let k := 2*n-1
  let L := Large F n
  let z : Place F n → Z L k := fun σ => toCycle L k (s σ) (hs σ)
  let x : Place F n → Absolute F n := fun σ => cls L k (z σ)
  refine ⟨x,top_unique ?_⟩
  intro y _
  obtain ⟨b,rfl⟩ := (LinearMap.range (stabilize F n)).mkQ_surjective y
  obtain ⟨c,rfl⟩ := cls_surjective L k b
  obtain ⟨a,w,v,hw,hc⟩ := ht (chain L k c) (chain_closed L k c)
  let wz := toCycle (Small F n) k w hw
  have hp : chain L k (pushZ (block F n) k wz) = push (block F n) k w :=
    (chain_push (block F n) wz).trans (congrArg (push (block F n) k) (chain_toCycle _ _ w hw))
  have hq : cls L k (pushZ (block F n) k wz) =
      induced (block F n) k (cls (Small F n) k wz) := (cls_push (block F n) wz).symm
  have he : c = (∑ σ, a σ • z σ) + pushZ (block F n) k wz + boundaryZ L k v := by
    apply chain_injective L k
    rw [hc]
    simp only [map_add, map_sum, map_smul, z, hp, chain_boundaryZ, chain_toCycle]
    rfl
  let U := Submodule.span ℚ (Set.range fun σ => project F n (x σ))
  change project F n (cls L k c) ∈ U
  rw [he,map_add (cls L k),map_add (cls L k),map_sum (cls L k),hq,cls_boundaryZ,add_zero]
  have hz : project F n (induced (block F n) k (cls (Small F n) k wz)) = 0 :=
    project_stabilize F n _
  rw [map_add,hz,add_zero,map_sum]
  refine U.sum_mem fun σ _ => ?_
  rw [map_smul,map_smul]
  exact U.smul_mem _ (Submodule.subset_span ⟨σ,rfl⟩)

end GoncharovHomology

namespace GoncharovCut.Presentation.Spec
open GoncharovHomology
variable (F : Type) [Field F] [NumberField F]

/-- A tuple formula in the ambient formal quotient, with a finite
representative for each full primitive. -/
structure BarComparison (n : ℕ) where
  value : (Fin (2*n-1) → Large F n) → Space (W F)
  cocycle : Cocycle value
  stable : ∀ w : OldBar F n, down (Small F n) (2*n-1) w = 0 →
    evaluate value (push (GoncharovHomology.block F n) (2*n-1) w) = 0
  represents : ∀ y ∈ (formal F).weights n, fullCut F y = 0 →
    ∃ c : NewBar F n, down (Large F n) (2*n-1) c = 0 ∧ evaluate value c = y

omit [NumberField F] in
/-- A witness on the lower rank group can be given on individual
tuples. A coboundary restricts to zero on every stabilized cycle. -/
theorem stable_of_coboundary (n : ℕ)
    (u : (Fin (2*n-1) → Large F n) → Space (W F))
    (b : Bar (Small F n) (2*n-1-1) →ₗ[ℚ] Space (W F))
    (h : ∀ g : Fin (2*n-1) → Small F n,
      u (GoncharovHomology.block F n ∘ g) =
        b (down (Small F n) (2*n-1) (Finsupp.single g 1)))
    (w : OldBar F n) (hw : down (Small F n) (2*n-1) w = 0) :
    evaluate u (push (GoncharovHomology.block F n) (2*n-1) w) = 0 := by
  have he (v : OldBar F n) :
      evaluate u (push (GoncharovHomology.block F n) (2*n-1) v) =
      b (down (Small F n) (2*n-1) v) := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
    | single g a =>
      rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
      congr 1
      simp [push,evaluate,h]
  rw [he,hw,map_zero]

theorem BarComparison.place_expansion (n : ℕ) (T : BarComparison F n)
    (h : PlaceChains F n) :
    ∃ s : Place F n → NewBar F n,
      (∀ σ, down (Large F n) (2*n-1) (s σ) = 0) ∧
      ∀ y ∈ (formal F).weights n, fullCut F y = 0 →
        ∃ a : Place F n → ℚ, y = ∑ σ, a σ • evaluate T.value (s σ) := by
  obtain ⟨s,hs,ht⟩ := h
  refine ⟨s,hs,?_⟩
  intro y hy hcut
  obtain ⟨c,hc,he⟩ := T.represents y hy hcut
  obtain ⟨a,w,v,hw,heq⟩ := ht c hc
  refine ⟨a,?_⟩
  rw [← he,heq,map_add,map_add,vanish T.value T.cocycle,T.stable w hw,add_zero,add_zero]
  simp only [map_sum,map_smul]

theorem BarComparison.weight_two_real (T : BarComparison F 2)
    (h : PlaceChains F 2) (hr : NumberField.InfinitePlace.nrComplexPlaces F = 0)
    (y : Space (W F)) (hy : y ∈ (formal F).weights 2) (hcut : fullCut F y = 0) :
    y = 0 := by
  have hzero : Fintype.card (Place F 2) = 0 := by
    rw [card_places,if_pos (by decide),hr]
  letI : IsEmpty (Place F 2) := Fintype.card_eq_zero_iff.mp hzero
  obtain ⟨s,_,hs⟩ := T.place_expansion F 2 h
  obtain ⟨a,ha⟩ := hs y hy hcut
  rw [ha,Finset.sum_of_isEmpty]

def BarComparison.toHomology (n : ℕ) (T : BarComparison F n) : HomologyComparison F n where
  edge := GoncharovHomology.period T.value T.cocycle
  kills := period_push (GoncharovHomology.block F n) T.value T.cocycle T.stable
  covers y hy hcut := by
    obtain ⟨c,hc,he⟩ := T.represents y hy hcut
    exact ⟨cls (Large F n) (2*n-1) (toCycle _ _ c hc),(period_at T.value T.cocycle c hc).trans he⟩

theorem primitiveBound_of_bar (i : ℕ)
    (h : ∀ j, j ≤ i → BorelYang F (j+2))
    (T : ∀ j, j ≤ i → BarComparison F (j+2)) : PrimitiveBound F i :=
  primitiveBound_of_homology F i h (fun j hj => (T j hj).toHomology F (j+2))

theorem primitiveBound_of_chains (i : ℕ)
    (h : ∀ j, j ≤ i → PlaceChains F (j+2))
    (T : ∀ j, j ≤ i → BarComparison F (j+2)) : PrimitiveBound F i :=
  primitiveBound_of_bar F i (fun j hj => borelYang_of_chains F (j+2) (h j hj)) T

end GoncharovCut.Presentation.Spec
open GoncharovCut.Presentation.Spec
#print axioms GoncharovHomology.borelYang_of_chains
#print axioms stable_of_coboundary
#print axioms BarComparison.place_expansion
#print axioms BarComparison.weight_two_real
#print axioms BarComparison.toHomology
#print axioms primitiveBound_of_bar
#print axioms primitiveBound_of_chains
