import GoncharovGenericResidue
import GoncharovSpecRelations
import GoncharovRatSpecSwap
import GoncharovRatAffineAct

/-!
# Generic commutation of the two rational specializations

For a fixed affine correlator normalize along the first specialization.
At all but finitely many values of the other parameter, the resulting
entries are regular in both orders and two distinct final residues remain.
Intersections of those cofinite sets allow arbitrary finite linear combinations.
-/
noncomputable section
open Filter
open scoped Classical
namespace GoncharovCut.Presentation.Spec
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 3100

variable {F : Type*} [Field F]

theorem switch_swap (F : Type*) [Field F] : Switch (swap F) :=
  ⟨fun x => by simp,by simp,swap_X F⟩

theorem avoid_collision {x y : RatFunc F} (h : x ≠ y) :
    ∀ᶠ a in cofinite, ev a x ≠ ev a y := by
  filter_upwards [generic_mem y,generic_mem (x-y),generic_ne (sub_ne_zero.mpr h)] with a hy hd hn
  have he := res_add (finiteResidue a) hd hy
  rw [sub_add_cancel] at he
  intro eq
  exact hn (add_right_cancel (he.symm.trans (eq.trans (zero_add _).symm)))

theorem generic_nonflat {X : Type*} (L : List X) (f : X → RatFunc F) (hf : ¬ Flat L f) :
    ∀ᶠ a in cofinite, ¬ Flat L (ev a ∘ f) := by
  unfold Flat at hf
  push_neg at hf
  obtain ⟨x,hx,y,hy,hne⟩ := hf
  filter_upwards [avoid_collision hne] with a ha
  exact fun h => ha (h x hx y hy)

theorem specialize_map {X : Type*} (a : F) (L : List X) (f : X → RatFunc F)
    (hi : ∀ x ∈ L, f x ∈ finiteRing a) (hn : ¬ Flat L (ev a ∘ f)) :
    atPoint a (cor (Arel (RatFunc F)) (L.map f)) = cor (Arel F) (L.map (ev a ∘ f)) := by
  rw [atPoint,sp_cor,word_integral,List.map_map]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hi x hx
  · intro h
    exact hn fun _ hx _ hy => h _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)

theorem generic_integral {X : Type*} (b : F) (L : List X) (f : X → Two F)
    (hi : ∀ x ∈ L, f x ∈ finiteRing (RatFunc.C b))
    (hn : ¬ Flat L (ev (RatFunc.C b) ∘ f)) :
    ∀ᶠ a in cofinite,
      atPoint a (atPoint (RatFunc.C b) (cor (Arel (Two F)) (L.map f))) =
        atPoint b (atPoint (RatFunc.C a) (act (swap F) (cor (Arel (Two F)) (L.map f)))) := by
  have h : ∀ᶠ a in cofinite, ∀ x ∈ L, Cross (swap F) b a (f x) :=
    (eventually_all_finite L.finite_toSet).mpr fun x hx => across b (switch_swap F) (f x) (hi x hx)
  filter_upwards [h,generic_nonflat L _ hn] with a ha hd
  let g := swap F ∘ f
  let u := ev (RatFunc.C a) ∘ g
  have he (x : X) (hx : x ∈ L) :
      (ev a ∘ ev (RatFunc.C b) ∘ f) x = (ev b ∘ u) x := (ha x hx).eq
  have hu : ¬ Flat L (ev b ∘ u) := by
    intro hu
    exact hd fun x hx y hy => (he x hx).trans ((hu x hx y hy).trans (he y hy).symm)
  have hg : ¬ Flat L (ev (RatFunc.C a) ∘ g) := by
    intro hv
    exact hu fun _ hx _ hy => congrArg (ev b) (hv _ hx _ hy)
  rw [specialize_map _ _ f hi hn,
    specialize_map a L (ev (RatFunc.C b) ∘ f) (fun x hx => (ha x hx).left') hd, act_cor,List.map_map,
    specialize_map (RatFunc.C a) L (swap F ∘ f) (fun x hx => (ha x hx).right) hg,
    specialize_map b L (ev (RatFunc.C a) ∘ swap F ∘ f) (fun x hx => (ha x hx).right') hu]
  exact congrArg (cor (Arel F)) (List.map_congr_left he)

theorem generic_cor (b : F) (L : List (Two F)) :
    ∀ᶠ a in cofinite, atPoint a (atPoint (RatFunc.C b) (cor (Arel (Two F)) L)) =
      atPoint b (atPoint (RatFunc.C a) (act (swap F) (cor (Arel (Two F)) L))) := by
  by_cases h : Flat L id
  · simp [cor_flat h]
  obtain ⟨M,hn,he⟩ := norm_presentation (finiteResidue (RatFunc.C b)) L h
  rw [he]
  refine generic_integral b M _ (fun x _ => x.property) ?_
  intro hflat
  apply hn
  intro x hx y hy
  have e := hflat x hx y hy
  change res (finiteResidue (RatFunc.C b)) x.val = res (finiteResidue (RatFunc.C b)) y.val at e
  rwa [res,dif_pos x.property,res,dif_pos y.property] at e

theorem generic_commute (b : F) (x : A (Two F)) :
    ∀ᶠ a in cofinite, atPoint a (atPoint (RatFunc.C b) x) =
      atPoint b (atPoint (RatFunc.C a) (act (swap F) x)) := by
  obtain ⟨y,rfl⟩ := (Arel (Two F)).mkQ_surjective x
  have h : ∀ᶠ a in cofinite, ∀ L ∈ y.support,
      atPoint a (atPoint (RatFunc.C b) (cor (Arel (Two F)) L)) =
        atPoint b (atPoint (RatFunc.C a) (act (swap F) (cor (Arel (Two F)) L))) :=
    (eventually_all_finite y.support.finite_toSet).mpr fun L _ => generic_cor b L
  filter_upwards [h] with a ha
  have hy : (Arel (Two F)).mkQ y = ∑ L ∈ y.support, y L • cor (Arel (Two F)) L := by
    have hh : y = ∑ L ∈ y.support, y L • symbol L := by
      simpa [symbol,Finsupp.sum] using (Finsupp.sum_single y).symm
    exact (congrArg (Arel (Two F)).mkQ hh).trans (by simp only [map_sum,map_smul,cor])
  rw [hy]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun L hL => congrArg (y L • ·) (ha L hL)

theorem exists_generic [Infinite F] (x : A (Two F)) :
    ∃ a : F, ∀ b ∈ ({0,1} : Set F), atPoint a (atPoint (RatFunc.C b) x) =
      atPoint b (atPoint (RatFunc.C a) (act (swap F) x)) := by
  have h : ∀ᶠ a in cofinite, ∀ b ∈ ({0,1} : Set F), atPoint a (atPoint (RatFunc.C b) x) =
      atPoint b (atPoint (RatFunc.C a) (act (swap F) x)) :=
    (eventually_all_finite (Set.finite_singleton 1 |>.insert 0)).mpr fun b _ => generic_commute b x
  exact h.exists

end GoncharovCut.Presentation.Spec
#print axioms GoncharovCut.Presentation.Spec.generic_commute
#print axioms GoncharovCut.Presentation.Spec.exists_generic
