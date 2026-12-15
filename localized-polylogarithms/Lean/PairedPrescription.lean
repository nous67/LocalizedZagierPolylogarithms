import PairedCountLaws

/-!
# The slot inequality for prescribed pairs on an actual partition

Write r for the number of elementary factors in a group. The counting
hypothesis is 2s - max(s_A,s_B,s_D) + 2 ≤ r. A product label fixes both of
its constituent factors when one sums over the different lifts. The
finite-set results below apply to each of those lifts without requiring
uniqueness of factorization of a product into two retained factors.

The lower bounds concern the use of this counting hypothesis uniformly.
A failure of the inequality by itself does not imply that a particular
counting estimate is false.
-/

noncomputable section
open Finset
open scoped Classical
namespace PairedPrescription
open PairedCount PairCondition
set_option maxHeartbeats 2400000

def length (N : ℕ) : ℕ := 10*N/3+1

def cost (a b d : ℕ) : ℕ := 2*(a+b+d) - max a (max b d)

theorem cost_bound {a b d M : ℕ} (h : a+b+d ≤ M) :
    cost a b d ≤ 5*M/3 := by
  unfold cost
  omega

/-- Distributing the frozen labels as evenly as possible attains the bound. -/
theorem balanced_cost (m : ℕ) :
    let a := (m+2)/3
    let b := (m+1)/3
    let d := m/3
    a+b+d = m ∧ b ≤ a ∧ d ≤ a ∧ cost a b d = 5*m/3 := by
  dsimp only [cost]
  have hm : m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 := by omega
  have he := Nat.mod_add_div m 3
  rcases hm with h|h|h <;> omega

theorem double_cost (a b d : ℕ) :
    cost (2*a) (2*b) (2*d) = 2 * cost a b d := by
  unfold cost
  omega

variable {ι C : Type} [DecidableEq ι] {A B D : Finset ι} {R : ℕ}

def load (A B D T : Finset ι) : ℕ :=
  cost (A ∩ T).card (B ∩ T).card (D ∩ T).card

theorem frame_inter (p : Frame ι C) (U T : Finset ι) :
    p.labels U ∩ p.labels T = p.labels (U ∩ T) := by
  unfold Frame.labels
  rw [union_inter_distrib_right,inter_union_distrib_left,inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp (p.separate U T),
      disjoint_iff_inter_eq_empty.mp (p.separate T U).symm,
      union_empty,empty_union,map_inter,map_inter]

theorem frame_load (p : Frame ι C) (A B D T : Finset ι) :
    load (p.labels A) (p.labels B) (p.labels D) (p.labels T) = 2 * load A B D T := by
  simp only [load,frame_inter,p.card,double_cost]

/-- The budget in terms of s = the number of frozen elementary slots.
A pair frame has no common elementary labels across distinct pairs. -/
def slotBudget (A B D T : Finset ι) (r : ℕ) : Prop :=
  2*T.card - max (A ∩ T).card (max (B ∩ T).card (D ∩ T).card) + 2 ≤ r

variable [Fintype ι] (g : Groups A B D R)
include g

theorem sum_frozen (T : Finset ι) :
    (A ∩ T).card + (B ∩ T).card + (D ∩ T).card = T.card := by
  have h₁ : Disjoint (A ∩ T) (B ∩ T) := g.ab.mono inter_subset_left inter_subset_left
  have h₂ : Disjoint (A ∩ T) (D ∩ T) := g.ad.mono inter_subset_left inter_subset_left
  have h₃ : Disjoint (B ∩ T) (D ∩ T) := g.bd.mono inter_subset_left inter_subset_left
  rw [← card_union_of_disjoint h₁,← card_union_of_disjoint
      (disjoint_union_left.mpr ⟨h₂,h₃⟩),← union_inter_distrib_right,
      ← union_inter_distrib_right,g.all,univ_inter]

theorem elementary_iff (T : Finset ι) :
    slotBudget A B D T R ↔ load A B D T + 2 ≤ R := by
  rw [slotBudget,load,cost,sum_frozen g]

theorem paired_iff (p : Frame ι C) (T : Finset ι) :
    slotBudget (p.labels A) (p.labels B) (p.labels D) (p.labels T) (2*R) ↔
      load A B D T + 1 ≤ R := by
  rw [slotBudget,frame_inter,frame_inter,frame_inter,p.card,p.card,p.card,p.card,
    load,cost,sum_frozen g]
  omega

/-- Construct a genuine frozen subset with a prescribed distribution. -/
theorem select_counts {a b d : ℕ} (ha : a ≤ R) (hb : b ≤ R) (hd : d ≤ R) :
    ∃ T : Finset ι, T.card = a+b+d ∧
      (A ∩ T).card = a ∧ (B ∩ T).card = b ∧ (D ∩ T).card = d := by
  obtain ⟨X,hX,cX⟩ := le_card_iff_exists_subset_card.mp (ha.trans_eq g.cardA.symm)
  obtain ⟨Y,hY,cY⟩ := le_card_iff_exists_subset_card.mp (hb.trans_eq g.cardB.symm)
  obtain ⟨Z,hZ,cZ⟩ := le_card_iff_exists_subset_card.mp (hd.trans_eq g.cardD.symm)
  let T := X ∪ Y ∪ Z
  have hA : A ∩ T = X := by
    rw [show T = X ∪ Y ∪ Z by rfl,inter_union_distrib_left,inter_union_distrib_left,
      inter_eq_right.mpr hX,disjoint_iff_inter_eq_empty.mp (g.ab.mono_right hY),
      disjoint_iff_inter_eq_empty.mp (g.ad.mono_right hZ),union_empty,union_empty]
  have hB : B ∩ T = Y := by
    rw [show T = X ∪ Y ∪ Z by rfl,inter_union_distrib_left,inter_union_distrib_left,
      inter_eq_right.mpr hY,disjoint_iff_inter_eq_empty.mp (g.ab.symm.mono_right hX),
      disjoint_iff_inter_eq_empty.mp (g.bd.mono_right hZ),empty_union,union_empty]
  have hD : D ∩ T = Z := by
    rw [show T = X ∪ Y ∪ Z by rfl,inter_union_distrib_left,inter_union_distrib_left,
      inter_eq_right.mpr hZ,disjoint_iff_inter_eq_empty.mp (g.ad.symm.mono_right hX),
      disjoint_iff_inter_eq_empty.mp (g.bd.symm.mono_right hY),empty_union,empty_union]
  refine ⟨T,?_,by rw [hA,cX],by rw [hB,cY],by rw [hD,cZ]⟩
  rw [← sum_frozen g T,hA,hB,hD,cX,cY,cZ]

theorem worst_load (M : ℕ) :
    ∃ T : Finset ι, T.card ≤ M ∧ load A B D T = 5*(min M (3*R))/3 := by
  let m := min M (3*R)
  have hm : m ≤ 3*R := min_le_right _ _
  obtain ⟨he,_,_,hc⟩ := balanced_cost m
  obtain ⟨T,ht,hA,hB,hD⟩ := select_counts g (a:=(m+2)/3) (b:=(m+1)/3) (d:=m/3)
    (by omega) (by omega) (by omega)
  refine ⟨T,ht.trans_le (he.trans_le (min_le_left _ _)),?_⟩
  rw [load,hA,hB,hD,hc]

theorem exact_budget (M j : ℕ) (hj : 0 < j) :
    (∀ T : Finset ι, T.card ≤ M → load A B D T + j ≤ R) ↔
      5*M/3+j ≤ R := by
  constructor
  · intro h
    obtain ⟨T,hT,hc⟩ := worst_load g M
    have he := h T hT
    omega
  · intro h T hT
    have hs := (sum_frozen g T).trans_le hT
    exact le_trans (Nat.add_le_add_right (cost_bound hs) _) h

/-- Sharp budget for Theorem 7.1 applied to arbitrary elementary slots. -/
theorem elementary_budget (M : ℕ) :
    (∀ T : Finset ι, T.card ≤ M → slotBudget A B D T R) ↔
      5*M/3 + 2 ≤ R := by
  simp_rw [elementary_iff g]
  exact exact_budget g M 2 (by decide)

/-- Sharp budget for any number of complete pairs on the given frame. -/
theorem paired_budget (p : Frame ι C) (M : ℕ) :
    (∀ T : Finset ι, T.card ≤ M →
      slotBudget (p.labels A) (p.labels B) (p.labels D) (p.labels T) (2*R)) ↔
      5*M/3 + 1 ≤ R := by
  simp_rw [paired_iff g p]
  exact exact_budget g M 1 (by decide)

theorem manuscript_budget (p : Frame ι C) (N : ℕ) :
    (∀ T : Finset ι, T.card ≤ 2*N →
      slotBudget (p.labels A) (p.labels B) (p.labels D) (p.labels T) (2*R)) ↔
      length N ≤ R := by
  rw [paired_budget g p,length,← mul_assoc]
  rfl

theorem manuscript_split (p : Frame ι C) (N : ℕ) :
    (∀ T : Finset ι, T.card ≤ 2*N →
      slotBudget (p.labels A) (p.labels B) (p.labels D) (p.labels T) (2*R)) ↔
      PairRange.Split N R :=
  (manuscript_budget g p N).trans (PairRange.split_iff _ _).symm

end PairedPrescription

#print axioms PairedPrescription.balanced_cost
#print axioms PairedPrescription.frame_load
#print axioms PairedPrescription.select_counts
#print axioms PairedPrescription.worst_load
#print axioms PairedPrescription.elementary_budget
#print axioms PairedPrescription.paired_budget
#print axioms PairedPrescription.manuscript_budget
#print axioms PairedPrescription.manuscript_split
