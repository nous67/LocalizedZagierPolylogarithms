import GoncharovArchPropagate

/-!
# Propagation with a moving argument

First propagate the eventual comparison with a fixed value to a
neighborhood of each limit point. A single nearby image point then
compares the moving argument with the fixed one on a common filter set.
-/
namespace GoncharovArch
open Filter
open scoped Topology

variable {A X J V : Type} [TopologicalSpace A] (e : X → A)

/-- Uniform comparison on a product of a filter set with two copies
of one neighborhood. -/
theorem near_triple (l : Filter J) (g : J → X → V) (p : A)
    (h : ∀ L : Filter (J × X × X), Tendsto Prod.fst L l →
      Tendsto (fun z => e z.2.1) L (𝓝 p) → Tendsto (fun z => e z.2.2) L (𝓝 p) →
      ∀ᶠ z in L, g z.1 z.2.1 = g z.1 z.2.2) :
    ∃ U ∈ 𝓝 p, ∃ t ∈ l, ∀ i ∈ t, ∀ x y, e x ∈ U → e y ∈ U → g i x = g i y := by
  let M := comap e (𝓝 p)
  have hr := h (l ×ˢ (M ×ˢ M)) tendsto_fst
    (tendsto_comap.comp (tendsto_fst.comp tendsto_snd))
    (tendsto_comap.comp (tendsto_snd.comp tendsto_snd))
  obtain ⟨t,ht,W,hW,htW⟩ := mem_prod_iff.mp hr
  obtain ⟨u,hu,v,hv,huv⟩ := mem_prod_iff.mp hW
  obtain ⟨u',hu',huu⟩ := mem_comap.mp hu
  obtain ⟨v',hv',hvv⟩ := mem_comap.mp hv
  refine ⟨u' ∩ v',inter_mem hu' hv',t,ht,fun i hi x y hx hy => ?_⟩
  have hxy : (x,y) ∈ W := huv ⟨huu hx.1,hvv hy.2⟩
  exact htW (show (i,x,y) ∈ t ×ˢ W from ⟨hi,hxy⟩)

variable (S : Set A) (hs : IsPreconnected S) (hd : S ⊆ closure (Set.range e))
    (c : X) (hc : e c ∈ S)

include hs hd hc

/-- This conclusion also controls nearby image points outside S. -/
theorem propagate_near (P : X → Prop) (h : ∀ p ∈ S, ∃ U ∈ 𝓝 p,
    ∀ x y, e x ∈ U → e y ∈ U → (P x ↔ P y)) (h0 : P c) (p : A) (hp : p ∈ S) :
    ∃ U ∈ 𝓝 p, ∀ x, e x ∈ U → P x := by
  let G := {a : A | ∀ z, e z = a → P z}
  let B := {a : A | ∀ z, e z = a → ¬ P z}
  have cover : S ⊆ interior G ∪ interior B := by
    intro q hq
    obtain ⟨U,hU,hu⟩ := h q hq
    obtain ⟨_,hz,⟨z,rfl⟩⟩ := mem_closure_iff_nhds.mp (hd hq) U hU
    by_cases hP : P z
    · left
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset hU ?_
      rintro a ha w rfl
      exact (hu z w hz ha).mp hP
    · right
      apply mem_interior_iff_mem_nhds.mpr
      refine mem_of_superset hU ?_
      rintro a ha w rfl hw
      exact hP ((hu z w hz ha).mpr hw)
  have hg : e c ∈ interior G :=
    (cover hc).resolve_right (fun hb => (show e c ∈ B from interior_subset hb) c rfl h0)
  rcases cover hp with hpg|hpb
  · exact ⟨G,mem_interior_iff_mem_nhds.mp hpg,fun x hx => hx x rfl⟩
  obtain ⟨q,hq,hqg,hqb⟩ := hs _ _ isOpen_interior isOpen_interior cover
    ⟨e c,hc,hg⟩ ⟨p,hp,hpb⟩
  have hn : G ∩ B ∈ 𝓝 q := inter_mem (mem_interior_iff_mem_nhds.mp hqg)
    (mem_interior_iff_mem_nhds.mp hqb)
  obtain ⟨_,⟨hz,hz'⟩,⟨z,rfl⟩⟩ := mem_closure_iff_nhds.mp (hd hq) _ hn
  exact False.elim (hz' z rfl (hz z rfl))

theorem switch (l : Filter J) (g : J → X → V)
    (h : ∀ p ∈ S, ∀ L : Filter (J × X × X), Tendsto Prod.fst L l →
      Tendsto (fun z => e z.2.1) L (𝓝 p) → Tendsto (fun z => e z.2.2) L (𝓝 p) →
      ∀ᶠ z in L, g z.1 z.2.1 = g z.1 z.2.2)
    (a : J → X) (p : A) (hp : p ∈ S) (ha : Tendsto (fun i => e (a i)) l (𝓝 p)) :
    ∀ᶠ i in l, g i (a i) = g i c := by
  let P := fun x : X => ∀ᶠ i in l, g i x = g i c
  have hP : ∀ q ∈ S, ∃ U ∈ 𝓝 q, ∀ x y, e x ∈ U → e y ∈ U → (P x ↔ P y) := by
    intro q hq
    obtain ⟨U,hU,t,ht,he⟩ := near_triple e l g q (h q hq)
    refine ⟨U,hU,fun x y hx hy => ?_⟩
    constructor
    · intro h0
      filter_upwards [ht,h0] with i hi hi'
      exact (he i hi x y hx hy).symm.trans hi'
    · intro h0
      filter_upwards [ht,h0] with i hi hi'
      exact (he i hi x y hx hy).trans hi'
  obtain ⟨U,hU,hu⟩ := propagate_near e S hs hd c hc P hP
    (Eventually.of_forall fun i => rfl) p hp
  obtain ⟨W,hW,t,ht,he⟩ := near_triple e l g p (h p hp)
  obtain ⟨_,⟨hx,hx'⟩,⟨x,rfl⟩⟩ := mem_closure_iff_nhds.mp (hd hp) _ (inter_mem hU hW)
  filter_upwards [ht,ha hW,hu x hx] with i hi hi' hi''
  exact (he i hi (a i) x hi' hx').trans hi''

end GoncharovArch
#print axioms GoncharovArch.near_triple
#print axioms GoncharovArch.propagate_near
#print axioms GoncharovArch.switch
