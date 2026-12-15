import PairedCount

/-!
# A single alphabet for every prescribed subset

The free index types are the differences between each full group and
the prescribed subset. The three free frames are restrictions of the
same frame as the prescribed products. Gluing the free tuples gives a
bijection onto the prescribed fibre of the full product support.
-/

noncomputable section
open NumberField Finset WeightFive.FourierCount
open scoped Classical
namespace PairedCount
open MainData GlobalSieve TileScales PairCondition
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] {C : Type*} {ι : Type}
  (p : Frame ι C)

def cut (X : Finset ι) : Frame X C where
  left := (Function.Embedding.subtype (· ∈ X)).trans p.left
  right := (Function.Embedding.subtype (· ∈ X)).trans p.right
  apart i j := p.apart i j

theorem cut_labels (X : Finset ι) : (cut p X).labels univ = p.labels X := by
  have he (f : ι ↪ C) :
      univ.map ((Function.Embedding.subtype (· ∈ X)).trans f) = X.map f := by
    ext z
    simp only [mem_map,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨i,i.property,hi⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  exact congrArg₂ (· ∪ ·) (he p.left) (he p.right)

variable [DecidableEq ι] [Fintype ι] {A B D T X Y Z : Finset ι}

/-- The three groups partition the entire set of paired labels. -/
structure Groups (A B D : Finset ι) (R : ℕ) : Prop where
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D
  all : A ∪ B ∪ D = univ
  cardA : A.card = R
  cardB : B.card = R
  cardD : D.card = R

/-- The chosen labels and the three blocks of remaining labels. -/
structure Partition (T X Y Z : Finset ι) : Prop where
  tx : Disjoint T X
  ty : Disjoint T Y
  tz : Disjoint T Z
  xy : Disjoint X Y
  xz : Disjoint X Z
  yz : Disjoint Y Z
  all : T ∪ (X ∪ (Y ∪ Z)) = univ

variable {N R : ℕ}

theorem Groups.partition (g : Groups A B D R) (T : Finset ι) :
    Partition T (A \ T) (B \ T) (D \ T) := by
  have hh (W : Finset ι) : Disjoint T (W \ T) :=
    disjoint_right.mpr fun _ hw => (mem_sdiff.mp hw).2
  refine ⟨hh A,hh B,hh D,g.ab.mono sdiff_subset sdiff_subset,
    g.ad.mono sdiff_subset sdiff_subset,g.bd.mono sdiff_subset sdiff_subset,?_⟩
  rw [← union_assoc (A \ T),← union_sdiff_distrib,← union_sdiff_distrib,g.all,
      union_sdiff_of_subset (subset_univ _)]

theorem Groups.config (g : Groups A B D R) (hT : T.card ≤ 2*N)
    (hB : (B ∩ T).card ≤ (A ∩ T).card) (hD : (D ∩ T).card ≤ (A ∩ T).card) :
    Configuration p (A ∩ T) (B ∩ T) (D ∩ T)
      (cut p (A \ T)) (cut p (B \ T)) (cut p (D \ T)) N R := by
  have h₁ : Disjoint (A ∩ T) (B ∩ T) := g.ab.mono inter_subset_left inter_subset_left
  have h₂ : Disjoint (A ∩ T) (D ∩ T) := g.ad.mono inter_subset_left inter_subset_left
  have h₃ : Disjoint (B ∩ T) (D ∩ T) := g.bd.mono inter_subset_left inter_subset_left
  have aux (U V W : Finset ι) :
      Disjoint (p.labels (U ∩ T) ∪ p.labels (V ∩ T)) ((cut p (W \ T)).labels univ) := by
    have hh (J : Finset ι) : Disjoint (J ∩ T) (W \ T) :=
      disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 (mem_inter.mp h).2
    rw [cut_labels,disjoint_union_left]
    exact ⟨p.disjoint (hh U),p.disjoint (hh V)⟩
  refine ⟨h₁,h₂,h₃,hB,hD,?_,?_,?_,?_,aux B D A,aux A D B,aux A B D⟩
  · rw [← card_union_of_disjoint h₁,← card_union_of_disjoint
      (disjoint_union_left.mpr ⟨h₂,h₃⟩), ← union_inter_distrib_right,
      ← union_inter_distrib_right, g.all,univ_inter]
    exact hT
  · rw [Fintype.card_coe, card_inter_add_card_sdiff,g.cardA]
  · rw [Fintype.card_coe, card_inter_add_card_sdiff,g.cardB]
  · rw [Fintype.card_coe, card_inter_add_card_sdiff,g.cardD]

section Glue
variable {V : Type}

/-- Insert the free tuples into their slots, retaining the other
coordinates of the prescribed vector. -/
def glue (v : ι → V) (x : X → V) (y : Y → V) (z : Z → V) (i : ι) : V :=
  if hx : i ∈ X then x ⟨i,hx⟩ else if hy : i ∈ Y then y ⟨i,hy⟩
  else if hz : i ∈ Z then z ⟨i,hz⟩ else v i

def part (X : Finset ι) (w : ι → V) : X → V := fun i => w i

namespace Partition
variable (e : Partition T X Y Z)
include e

theorem frozen (v : ι → V) (x : X → V) (y : Y → V) (z : Z → V) :
    ∀ i ∈ T, glue v x y z i = v i := by
  intro i hi
  simp [glue,disjoint_left.mp e.tx hi,disjoint_left.mp e.ty hi,disjoint_left.mp e.tz hi]

theorem parts (v : ι → V) (x : X → V) (y : Y → V) (z : Z → V) :
    (part X (glue v x y z),part Y (glue v x y z),part Z (glue v x y z)) = (x,y,z) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext i
  · simp [part,glue,i.property]
  · simp [part,glue,disjoint_right.mp e.xy i.property,i.property]
  · simp [part,glue,disjoint_right.mp e.xz i.property,disjoint_right.mp e.yz i.property,i.property]

theorem recover {v w : ι → V} (h : ∀ i ∈ T, w i = v i) :
    glue v (part X w) (part Y w) (part Z w) = w := by
  funext i
  have hi : i ∈ T ∪ (X ∪ (Y ∪ Z)) := e.all.symm ▸ mem_univ i
  simp only [mem_union] at hi
  unfold glue
  split_ifs with h₁ h₂ h₃
  · rfl
  · rfl
  · rfl
  · exact (h i (hi.resolve_right (fun a => a.elim h₁ fun b => b.elim h₂ h₃))).symm

theorem absent {i : ι} (hx : i ∉ X) (hy : i ∉ Y) (hz : i ∉ Z) : i ∈ T := by
  have hi : i ∈ T ∪ (X ∪ (Y ∪ Z)) := e.all.symm ▸ mem_univ i
  simpa only [mem_union,hx,hy,hz,or_false] using hi

end Partition
end Glue

variable (S : C → Finset (𝓞 F))

def fibre (T : Finset ι) (v : ι → 𝓞 F) :=
  (p.support S).filter fun z => ∀ i ∈ T, z i = v i

omit [DecidableEq ι] in
theorem cut_mem (X : Finset ι) {w : ι → 𝓞 F} (hw : w ∈ p.support S) :
    part X w ∈ (cut p X).support S :=
  ((cut p X).mem_support S _).mpr fun i => (p.mem_support S w).mp hw i

theorem glue_mem (e : Partition T X Y Z) {v : ι → 𝓞 F} (hv : v ∈ p.support S)
    {x : X → 𝓞 F} {y : Y → 𝓞 F} {z : Z → 𝓞 F}
    (hx : x ∈ (cut p X).support S) (hy : y ∈ (cut p Y).support S)
    (hz : z ∈ (cut p Z).support S) : glue v x y z ∈ fibre p S T v := by
  refine mem_filter.mpr ⟨(p.mem_support S _).mpr ?_,e.frozen v x y z⟩
  intro i
  unfold glue
  split_ifs with h₁ h₂ h₃
  · exact ((cut p X).mem_support S _).mp hx ⟨i,h₁⟩
  · exact ((cut p Y).mem_support S _).mp hy ⟨i,h₂⟩
  · exact ((cut p Z).mem_support S _).mp hz ⟨i,h₃⟩
  · exact (p.mem_support S v).mp hv i

theorem fibre_sum (e : Partition T X Y Z) {v : ι → 𝓞 F} (hv : v ∈ p.support S)
    (f : (ι → 𝓞 F) → ℝ) :
    (∑ w ∈ fibre p S T v, f w) =
      ∑ x ∈ (cut p X).support S, ∑ y ∈ (cut p Y).support S,
        ∑ z ∈ (cut p Z).support S, f (glue v x y z) := by
  let U := (cut p X).support S ×ˢ ((cut p Y).support S ×ˢ (cut p Z).support S)
  suffices (∑ w ∈ fibre p S T v, f w) = ∑ r ∈ U, f (glue v r.1 r.2.1 r.2.2) by
    simpa only [U,sum_product] using this
  refine sum_bij' (fun w _ => (part X w,part Y w,part Z w))
    (fun r _ => glue v r.1 r.2.1 r.2.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    have hm := (mem_filter.mp hw).1
    exact mem_product.mpr ⟨cut_mem p S X hm,mem_product.mpr
      ⟨cut_mem p S Y hm,cut_mem p S Z hm⟩⟩
  · intro r hr
    obtain ⟨hx,h⟩ := mem_product.mp hr
    exact glue_mem p S e hv hx (mem_product.mp h).1 (mem_product.mp h).2
  · exact fun w hw => e.recover (mem_filter.mp hw).2
  · exact fun r _ => e.parts _ _ _ _
  · exact fun w hw => congrArg f (e.recover (mem_filter.mp hw).2).symm

end PairedCount
#print axioms PairedCount.cut_labels
#print axioms PairedCount.Groups.partition
#print axioms PairedCount.Groups.config
#print axioms PairedCount.fibre_sum
