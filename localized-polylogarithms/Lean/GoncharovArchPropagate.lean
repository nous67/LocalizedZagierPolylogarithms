import Mathlib

/-!
# Propagating a locally constant predicate along a dense image

The image need not itself be connected. Density in the ambient
preconnected set prevents neighborhoods with opposite answers from
overlapping there. The pair lemma supplies the required neighborhoods
from convergence tests on filters of pairs.
-/
namespace GoncharovArch
open Filter
open scoped Topology

variable {A X : Type} [TopologicalSpace A] (e : X → A)

theorem near_pair (R : X → X → Prop) (p : A)
    (h : ∀ l : Filter (X × X), Tendsto (fun z => e z.1) l (𝓝 p) →
      Tendsto (fun z => e z.2) l (𝓝 p) → ∀ᶠ z in l, R z.1 z.2) :
    ∃ U ∈ 𝓝 p, ∀ x y, e x ∈ U → e y ∈ U → R x y := by
  let L := comap e (𝓝 p)
  have hr := h (L ×ˢ L) (tendsto_comap.comp tendsto_fst) (tendsto_comap.comp tendsto_snd)
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hr
  obtain ⟨u,hu,hus⟩ := mem_comap.mp hs
  obtain ⟨v,hv,hvt⟩ := mem_comap.mp ht
  exact ⟨u ∩ v,inter_mem hu hv,fun x y hx hy =>
    hst (show (x,y) ∈ s ×ˢ t from ⟨hus hx.1,hvt hy.2⟩)⟩

theorem propagate (S : Set A) (hs : IsPreconnected S) (hd : S ⊆ closure (Set.range e))
    (P : X → Prop) (h : ∀ p ∈ S, ∃ U ∈ 𝓝 p,
      ∀ x y, e x ∈ U → e y ∈ U → (P x ↔ P y))
    (x y : X) (hx : e x ∈ S) (hy : e y ∈ S) (h0 : P x) : P y := by
  let G := {a : A | ∀ z, e z = a → P z}
  let B := {a : A | ∀ z, e z = a → ¬ P z}
  have cover : S ⊆ interior G ∪ interior B := by
    intro p hp
    obtain ⟨U,hU,hu⟩ := h p hp
    obtain ⟨_,hz,⟨z,rfl⟩⟩ := mem_closure_iff_nhds.mp (hd hp) U hU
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
  by_contra hn
  have hg : e x ∈ interior G :=
    (cover hx).resolve_right (fun hb => (show e x ∈ B from interior_subset hb) x rfl h0)
  have hb : e y ∈ interior B :=
    (cover hy).resolve_left (fun hg' => hn ((show e y ∈ G from interior_subset hg') y rfl))
  obtain ⟨p,hp,hpg,hpb⟩ := hs _ _ isOpen_interior isOpen_interior cover
    ⟨e x,hx,hg⟩ ⟨e y,hy,hb⟩
  have hn' : G ∩ B ∈ 𝓝 p := inter_mem (mem_interior_iff_mem_nhds.mp hpg)
    (mem_interior_iff_mem_nhds.mp hpb)
  obtain ⟨_,⟨hz,hz'⟩,⟨z,rfl⟩⟩ := mem_closure_iff_nhds.mp (hd hp) _ hn'
  exact hz' z rfl (hz z rfl)

end GoncharovArch
#print axioms GoncharovArch.near_pair
#print axioms GoncharovArch.propagate
