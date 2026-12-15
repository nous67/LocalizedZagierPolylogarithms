import JointRaw
import KernelAssembly

/-!
# Individual labels for the regulator argument

With 4N+2 factors in each group there is no need to reorder groups
when prescribing at most 2N coordinates. The enumeration forgets no
coordinates and repeats none. It depends only on the frozen set.
-/
noncomputable section
open Finset PairedOne
open scoped Classical
namespace DirectLabels
variable {C : Type} [Fintype C] {r : ℕ}

structure Groups (C : Type) [Fintype C] (r : ℕ) where
  a : Finset C
  b : Finset C
  c : Finset C
  ab : Disjoint a b
  ac : Disjoint a c
  bc : Disjoint b c
  cover : a ∪ b ∪ c = univ
  ca : a.card = r
  cb : b.card = r
  cc : c.card = r

def len (s T : Finset C) := (s \ T).card - 1
abbrev Slot (s T : Finset C) := Option (Fin (len s T))

omit [Fintype C] in
theorem leftOver (s T : Finset C) (h : T.card < s.card) :
    0 < (s \ T).card ∧ (s ∩ T).card + len s T + 1 = s.card := by
  have hle := card_le_card (show s ∩ T ⊆ T from inter_subset_right)
  have he := card_sdiff_add_card_inter s T
  unfold len
  omega

def enum (s T : Finset C) (h : T.card < s.card) : Slot s T ≃ ↥(s \ T) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_option,Fintype.card_fin,Fintype.card_coe]
    have := (leftOver s T h).1
    unfold len
    omega)

def free (s T : Finset C) (h : T.card < s.card) : Labels C (len s T) :=
  ⟨(enum s T h none).val,fun i => (enum s T h (some i)).val⟩

def lab {k : ℕ} (x : Labels C k) := BlockIntegral.label x.head x.tail

omit [Fintype C] in
theorem entry (s T : Finset C) (h : T.card < s.card) (i : Slot s T) :
    lab (free s T h) i = (enum s T h i).val := by cases i <;> rfl

omit [Fintype C] in
theorem avoids (s T : Finset C) (h : T.card < s.card) (v w : Finset C) :
    (free s T h).avoids (v ∩ T ∪ w ∩ T) := by
  have h' (i : Slot s T) : (enum s T h i).val ∉ (v ∩ T ∪ w ∩ T) := by
    have hn := (mem_sdiff.mp (enum s T h i).property).2
    simp [hn]
  exact ⟨h' none,fun i => h' (some i)⟩

omit [Fintype C] in
theorem prod_split {M : Type*} [CommMonoid M] (s T : Finset C) (h : T.card < s.card)
    (v : C → M) :
    (∏ j ∈ s, v j) = (∏ j ∈ s ∩ T, v j) * ∏ i, v (lab (free s T h) i) := by
  simp_rw [entry]
  rw [(enum s T h).prod_comp (fun j : ↥(s \ T) => v j.val), prod_coe_sort,
    mul_comm,← prod_union (show Disjoint (s \ T) (s ∩ T) from
      disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2)]
  congr 1
  ext
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

namespace Groups
variable (G : Groups C r) (T : Finset C) (h : T.card < r)

theorem pieces : G.a ∩ T ∪ G.b ∩ T ∪ G.c ∩ T = T := by
  rw [← union_inter_distrib_right,← union_inter_distrib_right,G.cover,univ_inter]

theorem ab' : Disjoint (G.a ∩ T) (G.b ∩ T) :=
  G.ab.mono inter_subset_left inter_subset_left

theorem ac' : Disjoint (G.a ∩ T) (G.c ∩ T) :=
  G.ac.mono inter_subset_left inter_subset_left

theorem bc' : Disjoint (G.b ∩ T) (G.c ∩ T) :=
  G.bc.mono inter_subset_left inter_subset_left

theorem sum_card : (G.a ∩ T).card + (G.b ∩ T).card + (G.c ∩ T).card = T.card := by
  rw [← card_union_of_disjoint (G.ab' T), ← card_union_of_disjoint
    (disjoint_union_left.mpr ⟨G.ac' T,G.bc' T⟩), G.pieces]

def x := free G.a T (h.trans_eq G.ca.symm)
def y := free G.b T (h.trans_eq G.cb.symm)
def z := free G.c T (h.trans_eq G.cc.symm)

abbrev Index := ↥T ⊕ Slot G.a T ⊕ Slot G.b T ⊕ Slot G.c T

def index : G.Index T → C :=
  Sum.elim Subtype.val (Sum.elim (lab (G.x T h)) (Sum.elim (lab (G.y T h)) (lab (G.z T h))))

theorem onto : Function.Surjective (G.index T h) := by
  intro i
  by_cases hi : i ∈ T
  · exact ⟨.inl ⟨i,hi⟩,rfl⟩
  have aux (s : Finset C) (hs : T.card < s.card) (him : i ∈ s) :
      ∃ j, lab (free s T hs) j = i := by
    refine ⟨(enum s T hs).symm ⟨i,mem_sdiff.mpr ⟨him, hi⟩⟩,?_⟩
    rw [entry,Equiv.apply_symm_apply]
  have hv := mem_univ i
  rw [← G.cover] at hv
  rcases mem_union.mp hv with h'|hc
  · rcases mem_union.mp h' with ha|hb
    · obtain ⟨j,hj⟩ := aux G.a (by rwa [G.ca]) ha
      exact ⟨.inr (.inl j),hj⟩
    · obtain ⟨j,hj⟩ := aux G.b (by rwa [G.cb]) hb
      exact ⟨.inr (.inr (.inl j)),hj⟩
  · obtain ⟨j,hj⟩ := aux G.c (by rwa [G.cc]) hc
    exact ⟨.inr (.inr (.inr j)),hj⟩

include h in
theorem cardinal : Fintype.card (G.Index T) = Fintype.card C := by
  have h1 := (leftOver G.a T (by rwa [G.ca])).2
  have h2 := (leftOver G.b T (by rwa [G.cb])).2
  have h3 := (leftOver G.c T (by rwa [G.cc])).2
  have h4 := G.sum_card T
  have hc := congrArg Finset.card G.cover
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨G.ac,G.bc⟩),
    card_union_of_disjoint G.ab,card_univ] at hc
  simp only [Index,Slot,Fintype.card_sum,Fintype.card_coe,Fintype.card_option,Fintype.card_fin]
  omega

def order : G.Index T ≃ C :=
  Equiv.ofBijective (G.index T h)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨G.onto T h,G.cardinal T h⟩)

end Groups
end DirectLabels
#print axioms DirectLabels.Groups.order
#print axioms DirectLabels.prod_split
