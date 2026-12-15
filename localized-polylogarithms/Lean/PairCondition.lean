import PairTransfer
import CenterFamily

/-!
# Conditioning on the products of pairs of prescribed elements

Each prescribed pair consists of two distinct elementary labels. The
sample space of elementary assignments is finite, but the product map
need not be injective. Conditioning at a supported product tuple adds
all elementary masses in its fibre. The denominator is exactly the
product of the paired marginal masses, and the uniform error survives
without any lower bound on the individual masses.
-/
noncomputable section
open Finset NumberField CenterFamily
open scoped Classical
namespace PairCondition

/-- The left and right elementary labels, all distinct. -/
structure Frame (ι C : Type*) where
  left : ι ↪ C
  right : ι ↪ C
  apart : ∀ i j, left i ≠ right j

namespace Frame

variable {ι C : Type*} (p : Frame ι C)
    {F : Type} [Field F]

def labels (T : Finset ι) : Finset C :=
  T.map p.left ∪ T.map p.right

theorem separate (T U : Finset ι) : Disjoint (T.map p.left) (U.map p.right) := by
  rw [Finset.disjoint_left]
  intro j hj hk
  obtain ⟨s,_,rfl⟩ := mem_map.mp hj
  obtain ⟨t,_,ht⟩ := mem_map.mp hk
  exact p.apart s t ht.symm

theorem card (T : Finset ι) : (p.labels T).card = 2*T.card := by
  rw [labels,card_union_of_disjoint (p.separate T T),card_map,card_map,two_mul]

theorem disjoint {T U : Finset ι} (h : Disjoint T U) : Disjoint (p.labels T) (p.labels U) := by
  simp only [labels,disjoint_union_left,disjoint_union_right,Finset.disjoint_map]
  exact ⟨⟨h,(p.separate U T).symm⟩,⟨p.separate T U,h⟩⟩

theorem freeze_of_pairs (a : 𝓞 F) (T : Finset ι) (u : C → 𝓞 F) (y : ι → 𝓞 F)
    (h : ∀ i ∈ T, u (p.left i) * u (p.right i) = y i) :
    freeze a (p.labels T) u = a * ∏ i ∈ T, y i := by
  rw [freeze,labels,prod_union (p.separate T T),prod_map,prod_map,← prod_mul_distrib]
  exact congrArg (a * ·) (prod_congr rfl h)

variable (S : C → Finset (𝓞 F))

abbrev Draw (i : ι) := ↥(S (p.left i)) × ↥(S (p.right i))

abbrev Sample := ∀ i, p.Draw S i

def products (x : p.Sample S) : ι → 𝓞 F :=
  fun i => (x i).1.val * (x i).2.val

/-- Slots outside the prescribed labels are unused. -/
def assign (x : p.Sample S) : C → 𝓞 F :=
  Function.extend p.left (fun i => (x i).1.val)
    (Function.extend p.right (fun i => (x i).2.val) 0)

theorem assign_left (x : p.Sample S) (i : ι) : p.assign S x (p.left i) = (x i).1.val :=
  p.left.injective.extend_apply _ _ _

theorem assign_right (x : p.Sample S) (i : ι) : p.assign S x (p.right i) = (x i).2.val := by
  rw [assign,Function.extend_apply' _ _ _ (by rintro ⟨j,hj⟩; exact p.apart j i hj)]
  exact p.right.injective.extend_apply _ _ _

theorem assign_mem (x : p.Sample S) (T : Finset ι) :
    ∀ i ∈ p.labels T, p.assign S x i ∈ S i := by
  intro i hi
  rcases mem_union.mp hi with hj | hj
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hj
    rw [assign_left]
    exact (x j).1.property
  · obtain ⟨j,_,rfl⟩ := mem_map.mp hj
    rw [assign_right]
    exact (x j).2.property

theorem freeze_assign (x : p.Sample S) (a : 𝓞 F) (T : Finset ι) :
    freeze a (p.labels T) (p.assign S x) = a * ∏ i ∈ T, p.products S x i := by
  apply p.freeze_of_pairs
  intro i _
  rw [assign_left,assign_right]
  rfl

/-- Every component is supported by its two elementary draws. -/
def Supported (y : ι → 𝓞 F) : Prop :=
  ∀ i, ∃ a ∈ S (p.left i), ∃ b ∈ S (p.right i), a*b = y i

theorem supported_iff (y : ι → 𝓞 F) :
    p.Supported S y ↔ ∃ x : p.Sample S, p.products S x = y := by
  constructor
  · intro hy
    choose a ha b hb hab using hy
    exact ⟨fun i => (⟨a i,ha i⟩,⟨b i,hb i⟩),funext hab⟩
  · rintro ⟨x,rfl⟩ i
    exact ⟨_,(x i).1.property,_,(x i).2.property,rfl⟩

def representative (y : ι → 𝓞 F) (hy : p.Supported S y) : C → 𝓞 F :=
  p.assign S ((p.supported_iff S y).mp hy).choose

theorem retained (y : ι → 𝓞 F) (hy : p.Supported S y) (T : Finset ι) :
    ∀ i ∈ p.labels T, p.representative S y hy i ∈ S i :=
  p.assign_mem S _ T

theorem freeze_representative (y : ι → 𝓞 F) (hy : p.Supported S y) (a : 𝓞 F) (T : Finset ι) :
    freeze a (p.labels T) (p.representative S y hy) = a * ∏ i ∈ T, y i := by
  rw [representative,freeze_assign,((p.supported_iff S y).mp hy).choose_spec]

variable [Fintype ι] (w : C → 𝓞 F → ℝ)

def atom (i : ι) (z : p.Draw S i) : ℝ :=
  w (p.left i) z.1.val * w (p.right i) z.2.val

def weight (x : p.Sample S) : ℝ :=
  ∏ i, p.atom S w i (x i)

def marginal (i : ι) (z : 𝓞 F) : ℝ :=
  ∑ x : p.Draw S i, if x.1.val * x.2.val = z then p.atom S w i x else 0

def fibre (y : ι → 𝓞 F) : Finset (p.Sample S) :=
  univ.filter fun x => p.products S x = y

def denominator (y : ι → 𝓞 F) : ℝ :=
  ∑ x ∈ p.fibre S y, p.weight S w x

def condition (y : ι → 𝓞 F) (N : (C → 𝓞 F) → ℝ) : ℝ :=
  (∑ x ∈ p.fibre S y, p.weight S w x * N (p.assign S x)) / p.denominator S w y

theorem weight_product (x : p.Sample S) :
    p.weight S w x = ∏ j ∈ p.labels univ, w j (p.assign S x j) := by
  rw [labels,prod_union (p.separate _ _),prod_map,prod_map,← prod_mul_distrib]
  simp only [weight,atom,assign_left,assign_right]

theorem denominator_product (y : ι → 𝓞 F) :
    p.denominator S w y = ∏ i, p.marginal S w i (y i) := by
  unfold denominator fibre marginal
  rw [sum_filter, Fintype.prod_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [prod_ite_zero]
  simp only [mem_univ,forall_true_left,funext_iff,weight,products]

theorem weight_pos (hw : ∀ i, ∀ x ∈ S i, 0 < w i x) (x : p.Sample S) :
    0 < p.weight S w x :=
  prod_pos fun i _ => mul_pos (hw _ _ (x i).1.property) (hw _ _ (x i).2.property)

theorem pos_iff (hw : ∀ i, ∀ x ∈ S i, 0 < w i x) (y : ι → 𝓞 F) :
    0 < p.denominator S w y ↔ p.Supported S y := by
  rw [supported_iff]
  constructor
  · contrapose!
    intro h
    have hs : p.fibre S y = ∅ := filter_false_of_mem (fun x _ => h x)
    simp [denominator,hs]
  · rintro ⟨x,hx⟩
    exact sum_pos (fun z _ => p.weight_pos S w hw z)
      ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

variable (hw : ∀ i, ∀ x ∈ S i, 0 < w i x) (y : ι → 𝓞 F)
  (hy : p.Supported S y) (A B D : Finset ι)

include hw hy

theorem bound (N R : (C → 𝓞 F) → ℝ) (ε : ℝ)
    (he : ∀ u, (∀ j ∈ p.labels A ∪ p.labels B ∪ p.labels D, u j ∈ S j) →
      |N u - R u| ≤ ε) :
    |p.condition S w y N - p.condition S w y R| ≤ ε := by
  have hd := (p.pos_iff S w hw y).mpr hy
  rw [condition,condition,← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd,
    denominator,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have h : ∀ j ∈ p.labels A ∪ p.labels B ∪ p.labels D, p.assign S x j ∈ S j := by
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · rcases mem_union.mp hj with hj|hj
      · exact p.assign_mem S x A j hj
      · exact p.assign_mem S x B j hj
    · exact p.assign_mem S x D j hj
  rw [← mul_sub,abs_mul,abs_of_pos (p.weight_pos S w hw x),mul_comm ε]
  exact mul_le_mul_of_nonneg_left (he _ h) (p.weight_pos S w hw x).le

theorem collapse (a b c : 𝓞 F) (R : (C → 𝓞 F) → ℝ)
    (hR : ∀ u v, freeze a (p.labels A) u = freeze a (p.labels A) v →
      freeze b (p.labels B) u = freeze b (p.labels B) v →
      freeze c (p.labels D) u = freeze c (p.labels D) v → R u = R v) :
    p.condition S w y R = R (p.representative S y hy) := by
  have hd := (p.pos_iff S w hw y).mpr hy
  rw [condition,div_eq_iff hd.ne',mul_comm,denominator,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have hprod := (mem_filter.mp hx).2
  apply congrArg (_ * ·)
  apply hR <;> rw [freeze_assign,hprod,freeze_representative]

theorem estimate (a b c : 𝓞 F) (N R : (C → 𝓞 F) → ℝ) (ε : ℝ)
    (hR : ∀ u v, freeze a (p.labels A) u = freeze a (p.labels A) v →
      freeze b (p.labels B) u = freeze b (p.labels B) v →
      freeze c (p.labels D) u = freeze c (p.labels D) v → R u = R v)
    (he : ∀ u, (∀ j ∈ p.labels A ∪ p.labels B ∪ p.labels D, u j ∈ S j) →
      |N u - R u| ≤ ε) :
    |p.condition S w y N - R (p.representative S y hy)| ≤ ε := by
  rw [← p.collapse S w hw y hy A B D a b c R hR]
  exact p.bound S w hw y hy A B D N R ε he

end Frame
end PairCondition
#print axioms PairCondition.Frame.card
#print axioms PairCondition.Frame.disjoint
#print axioms PairCondition.Frame.freeze_of_pairs
#print axioms PairCondition.Frame.supported_iff
#print axioms PairCondition.Frame.retained
#print axioms PairCondition.Frame.freeze_representative
#print axioms PairCondition.Frame.weight_product
#print axioms PairCondition.Frame.denominator_product
#print axioms PairCondition.Frame.weight_pos
#print axioms PairCondition.Frame.pos_iff
#print axioms PairCondition.Frame.bound
#print axioms PairCondition.Frame.collapse
#print axioms PairCondition.Frame.estimate
