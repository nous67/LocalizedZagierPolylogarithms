import Mathlib

/-!
# A finite net for all coordinate rectangles of a discrete probability law

Each side of a rectangle determines a cut in a linearly ordered chain.
Two such cuts differ on exactly the difference of their masses. Binning
masses to resolution η therefore costs at most η per side, even for laws
with atoms. Empty intervals, singletons, infinite endpoints, open endpoints
and closed endpoints are covered by the same argument.
-/

noncomputable section
open Finset
open scoped Classical
namespace RectangleNet

variable {J Y : Type*} [Fintype Y]

def box (z : Y → J → ℝ) (R : J → Set ℝ) : Finset Y :=
  univ.filter fun y => ∀ j, z y j ∈ R j

@[simp] theorem mem_box (z : Y → J → ℝ) (R : J → Set ℝ) (y : Y) :
    y ∈ box z R ↔ ∀ j, z y j ∈ R j := by simp [box]

abbrev Code (J : Type*) (η : ℝ) := Bool × J → Fin (⌊1/η⌋₊ + 1)

theorem card_code (J : Type*) [Fintype J] [DecidableEq J] (η : ℝ) :
    Fintype.card (Code J η) = (⌊1/η⌋₊+1)^(2*Fintype.card J) := by
  simp [Code]

private def side (z : Y → J → ℝ) (i : Bool × J) (R : J → Set ℝ) : Finset Y :=
  univ.filter fun y => ∃ x ∈ R i.2, (if i.1 then z y i.2 else -z y i.2) ≤
    (if i.1 then x else -x)

private theorem mem_side (z : Y → J → ℝ) (i : Bool × J) (R : J → Set ℝ) (y : Y) :
    y ∈ side z i R ↔ ∃ x ∈ R i.2,
      (if i.1 then z y i.2 else -z y i.2) ≤ (if i.1 then x else -x) := by
  simp only [side,mem_filter,mem_univ,true_and]

private theorem chain (z : Y → J → ℝ) (i : Bool × J) (R S : J → Set ℝ) :
    side z i R ⊆ side z i S ∨ side z i S ⊆ side z i R := by
  by_cases h : side z i R ⊆ side z i S
  · exact Or.inl h
  obtain ⟨x,hx,hm⟩ := Finset.not_subset.mp h
  right
  intro y hy
  obtain ⟨u,hu,hxu⟩ := (mem_side z i R x).mp hx
  obtain ⟨v,hv,hyv⟩ := (mem_side z i S y).mp hy
  rcases le_total (if i.1 then z y i.2 else -z y i.2)
      (if i.1 then z x i.2 else -z x i.2) with hl | hr
  · exact (mem_side z i R y).mpr ⟨u,hu,hl.trans hxu⟩
  · exact (hm ((mem_side z i S x).mpr ⟨v,hv,hr.trans hyv⟩)).elim

private theorem sides (z : Y → J → ℝ) (R : J → Set ℝ) (h : ∀ j, (R j).OrdConnected)
    (y : Y) : y ∈ box z R ↔ ∀ i, y ∈ side z i R := by
  rw [mem_box]
  constructor
  · intro hy i
    exact (mem_side _ _ _ _).mpr ⟨z y i.2,hy i.2,le_rfl⟩
  · intro hy j
    obtain ⟨a,ha,hl⟩ := (mem_side _ _ _ _).mp (hy (false,j))
    obtain ⟨b,hb,hu⟩ := (mem_side _ _ _ _).mp (hy (true,j))
    exact (h j).out ha hb ⟨neg_le_neg_iff.mp hl,hu⟩

private theorem bin_bound {a b η : ℝ} (ha : 0 ≤ a) (hη : 0 < η)
    (h : ⌊a/η⌋₊ = ⌊b/η⌋₊) : b - a ≤ η := by
  have hu := Nat.lt_floor_add_one (b/η)
  rw [← h] at hu
  have hl := Nat.floor_le (div_nonneg ha hη.le)
  have h₁ := (div_lt_iff₀ hη).mp hu
  have h₂ := (le_div_iff₀ hη).mp hl
  linarith only [h₁,h₂]

variable [DecidableEq Y]

omit [Fintype Y] in
theorem nested (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) {η : ℝ} (hη : 0 < η)
    (A B : Finset Y) (h : A ⊆ B)
    (hs : ⌊(∑ y ∈ A, p y)/η⌋₊ = ⌊(∑ y ∈ B, p y)/η⌋₊) :
    ∃ E : Finset Y, (∀ y, y ∉ E → (y ∈ A ↔ y ∈ B)) ∧ (∑ y ∈ E, p y) ≤ η := by
  refine ⟨B \ A,?_,?_⟩
  · intro y hy
    exact ⟨fun ha => h ha, fun hb => of_not_not fun ha => hy (mem_sdiff.mpr ⟨hb,ha⟩)⟩
  · rw [eq_sub_iff_add_eq.mpr (sum_sdiff (f := p) h)]
    exact bin_bound (sum_nonneg fun y _ => hp y) hη hs

theorem union_bound {I : Type*} [Fintype I] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y)
    {η : ℝ} (S : I → Finset Y) (hs : ∀ i, ∑ y ∈ S i, p y ≤ η) :
    ∑ y ∈ univ.biUnion S, p y ≤ (Fintype.card I : ℝ)*η := by
  let q (i : I) (y : Y) : ℝ := if y ∈ S i then p y else 0
  have pos (i : I) (y : Y) : 0 ≤ q i y := by unfold q; split <;> simp [hp]
  have hall (i : I) : ∑ y, q i y ≤ η := by
    simpa [q] using hs i
  calc
    _ ≤ ∑ y ∈ univ.biUnion S, ∑ i, q i y := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
      have ht := Finset.single_le_sum (f := fun i => q i y) (fun j _ => pos j y) (mem_univ i)
      simpa only [q,if_pos hi] using ht
    _ ≤ ∑ y, ∑ i, q i y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => sum_nonneg fun i _ => pos i y)
    _ ≤ _ := by
      rw [sum_comm]
      exact (sum_le_sum (fun i _ => hall i)).trans (by simp)

variable [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- A fixed table indexed independently of the coordinates and the law.
The entries can repeat, including on unused codes. -/
theorem net (p : Y → ℝ) (z : Y → J → ℝ) {η : ℝ}
    (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y ≤ 1) (hη : 0 < η) :
    ∃ grid : Code J η → Finset Y,
      (∀ t, ∃ R : J → Set ℝ, (∀ j, (R j).OrdConnected) ∧ grid t = box z R) ∧
      ∀ R : J → Set ℝ, (∀ j, (R j).OrdConnected) →
        ∃ (t : Code J η) (S : Finset Y), (∀ y, y ∉ S → (y ∈ box z R ↔ y ∈ grid t)) ∧
          ∑ y ∈ S, p y ≤ 2*(Fintype.card J:ℝ)*η := by
  let Rect := {R : J → Set ℝ // ∀ j, (R j).OrdConnected}
  letI : Nonempty Rect := ⟨⟨fun _ => Set.univ,fun _ => Set.ordConnected_univ⟩⟩
  have mass (A : Finset Y) : ∑ y ∈ A, p y ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hp y)).trans hn
  let code : Rect → Code J η := fun R i =>
    ⟨⌊(∑ y ∈ side z i R.val, p y)/η⌋₊,Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (mass _) hη.le))⟩
  let rep := Function.invFun code
  let grid : Code J η → Finset Y := fun t => box z (rep t).val
  refine ⟨grid, fun t => ⟨(rep t).val,(rep t).property,rfl⟩, ?_⟩
  intro R hR
  let t := code ⟨R,hR⟩
  let T := (rep t).val
  have same : code (rep t) = t := Function.invFun_eq ⟨⟨R,hR⟩, rfl⟩
  have h₀ (i : Bool × J) :
      ∃ E : Finset Y, (∀ y, y ∉ E → (y ∈ side z i R ↔ y ∈ side z i T)) ∧ (∑ y ∈ E, p y) ≤ η := by
    have he : ⌊(∑ y ∈ side z i R, p y)/η⌋₊ = ⌊(∑ y ∈ side z i T, p y)/η⌋₊ :=
      congrArg Fin.val (congrFun same.symm i)
    rcases chain z i R T with h | h
    · exact nested p hp hη _ _ h he
    · obtain ⟨E,hh,hm⟩ := nested p hp hη _ _ h he.symm
      exact ⟨E,fun y hy => (hh y hy).symm,hm⟩
  choose S hs hm using h₀
  refine ⟨t,univ.biUnion S,?_,?_⟩
  · intro y hy
    change y ∈ box z R ↔ y ∈ box z T
    rw [sides z R hR,sides z T (rep t).property]
    exact forall_congr' (fun i => hs i y (fun he => hy (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)))
  · simpa [Fintype.card_prod] using union_bound p hp S hm

/-- The number of distinct representative rectangles depends only on
the ambient dimension and accuracy. -/
theorem cover (p : Y → ℝ) (z : Y → J → ℝ) {η : ℝ}
    (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y ≤ 1) (hη : 0 < η) :
    ∃ tests : Finset (Finset Y),
      tests.card ≤ (⌊1/η⌋₊+1)^(2*Fintype.card J) ∧
      (∀ a ∈ tests, ∃ R : J → Set ℝ, (∀ j, (R j).OrdConnected) ∧ a = box z R) ∧
      ∀ R : J → Set ℝ, (∀ j, (R j).OrdConnected) →
        ∃ a ∈ tests, ∃ S : Finset Y, (∀ y, y ∉ S → (y ∈ box z R ↔ y ∈ a)) ∧
          ∑ y ∈ S, p y ≤ 2*(Fintype.card J:ℝ)*η := by
  obtain ⟨grid,hr,hg⟩ := net p z hp hn hη
  refine ⟨univ.image grid,?_,?_,?_⟩
  · rw [← card_code J η]
    exact card_image_le.trans (le_of_eq card_univ)
  · intro a ha
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha
    exact hr t
  · intro R hR
    obtain ⟨t,S,hs,hm⟩ := hg R hR
    exact ⟨grid t,mem_image_of_mem _ (mem_univ t),S,hs,hm⟩

end RectangleNet
#print axioms RectangleNet.card_code
#print axioms RectangleNet.nested
#print axioms RectangleNet.union_bound
#print axioms RectangleNet.net
#print axioms RectangleNet.cover
