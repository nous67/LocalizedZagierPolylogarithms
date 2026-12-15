import PairCondition

/-!
# The product law and the normalized signed sum

The law of a tuple of product labels assigns each tuple the product of
its individual marginal masses. The two frames below index prescribed
and free draws. The signed test can include an equation indicator, the
desired scale factor, and an arbitrary function of the paired tuple.
-/
noncomputable section
open Finset NumberField CenterFamily
open scoped Classical
namespace PairCondition.Frame
set_option maxHeartbeats 1600000

variable {ι κ C : Type*} (p : PairCondition.Frame ι C)
    {F : Type} [Field F] (S : C → Finset (𝓞 F)) (w : C → 𝓞 F → ℝ)

def values (i : ι) : Finset (𝓞 F) :=
  univ.image (fun z : p.Draw S i => z.1.val * z.2.val)

theorem mem_values (i : ι) (v : 𝓞 F) :
    v ∈ p.values S i ↔ ∃ a ∈ S (p.left i), ∃ b ∈ S (p.right i), a*b = v := by
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact ⟨_,z.1.property,_,z.2.property,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image.mpr ⟨(⟨a,ha⟩,⟨b,hb⟩),mem_univ _,rfl⟩

theorem atom_total (h : ∀ i, ∑ x ∈ S i, w i x = 1) (i : ι) :
    ∑ z, p.atom S w i z = 1 := by
  unfold atom Draw
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,Finset.sum_coe_sort,h,mul_one]

theorem marginal_total (h : ∀ i, ∑ x ∈ S i, w i x = 1) (i : ι) :
    ∑ z ∈ p.values S i, p.marginal S w i z = 1 := by
  refine (sum_image' (p.atom S w i) (fun x _ => ?_)).trans (p.atom_total S w h i)
  rw [marginal,sum_filter]

theorem marginal_pos (hw : ∀ i, ∀ x ∈ S i, 0 < w i x)
    (i : ι) (v : 𝓞 F) (hv : v ∈ p.values S i) :
    0 < p.marginal S w i v := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  unfold marginal
  rw [← sum_filter]
  exact sum_pos (fun x _ => mul_pos (hw _ _ x.1.property) (hw _ _ x.2.property))
    ⟨z,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

variable [Fintype ι]

def support : Finset (ι → 𝓞 F) := Fintype.piFinset (p.values S)

theorem mem_support (y : ι → 𝓞 F) :
    y ∈ p.support S ↔ p.Supported S y := by
  simp only [support,Fintype.mem_piFinset,mem_values,Supported]

theorem support_image : p.support S = univ.image (p.products S) := by
  ext y
  simp only [mem_support,supported_iff,mem_image,mem_univ,true_and]

theorem weight_total (h : ∀ i, ∑ x ∈ S i, w i x = 1) : ∑ z, p.weight S w z = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (p.atom S w)]
  simp [atom_total _ _ _ h]

theorem law_total (h : ∀ i, ∑ x ∈ S i, w i x = 1) :
    (∑ y ∈ p.support S, ∏ i, p.marginal S w i (y i)) = 1 := by
  rw [support_image]
  refine (sum_image' (p.weight S w) (fun x _ => ?_)).trans (p.weight_total S w h)
  exact (p.denominator_product S w (p.products S x)).symm

/-- Pushforward of all free elementary draws, keeping every collision. -/
theorem push (Ψ : (ι → 𝓞 F) → ℝ) :
    (∑ y ∈ p.support S, (∏ i, p.marginal S w i (y i)) * Ψ y) =
      ∑ x, p.weight S w x * Ψ (p.products S x) := by
  rw [support_image]
  apply sum_image'
  intro x _
  rw [← denominator_product,denominator,fibre,sum_mul]
  refine sum_congr rfl (fun u hu => ?_)
  rw [(mem_filter.mp hu).2]

/-- Summing over product tuples against a conditional signed average
recovers the original elementary sum against every paired test. -/
theorem disintegrate (hw : ∀ i, ∀ x ∈ S i, 0 < w i x)
    (N : (C → 𝓞 F) → ℝ) (φ : (ι → 𝓞 F) → ℝ) :
    (∑ y ∈ p.support S, (∏ i, p.marginal S w i (y i)) * p.condition S w y N * φ y) =
      ∑ x, p.weight S w x * N (p.assign S x) * φ (p.products S x) := by
  rw [support_image]
  apply sum_image'
  intro x _
  have hs : p.Supported S (p.products S x) := (p.supported_iff S _).mpr ⟨x,rfl⟩
  have hd := (p.pos_iff S w hw _).mpr hs
  rw [← denominator_product,condition,mul_div_cancel₀ _ hd.ne',sum_mul]
  refine sum_congr rfl (fun u hu => ?_)
  rw [(mem_filter.mp hu).2]

variable [Fintype κ] (q : PairCondition.Frame κ C)

/-- The marginal of the full paired law, normalized by the product of
the prescribed marginal masses. -/
def normalized (y : ι → 𝓞 F) (Ψ : (ι → 𝓞 F) → (κ → 𝓞 F) → ℝ) :=
  (∑ z ∈ q.support S, ((∏ i, p.marginal S w i (y i)) *
    (∏ j, q.marginal S w j (z j))) * Ψ y z) / (∏ i, p.marginal S w i (y i))

theorem normalized_eq (hw : ∀ i, ∀ x ∈ S i, 0 < w i x) (y : ι → 𝓞 F)
    (hy : p.Supported S y) (Ψ : (ι → 𝓞 F) → (κ → 𝓞 F) → ℝ) :
    p.normalized S w q y Ψ =
      (∑ x ∈ p.fibre S y, p.weight S w x *
        (∑ z, q.weight S w z * Ψ (p.products S x) (q.products S z))) /
        p.denominator S w y := by
  have he : ∀ x ∈ p.fibre S y, p.products S x = y := fun _ hx => (mem_filter.mp hx).2
  have hd := (p.pos_iff S w hw _).mpr hy
  unfold normalized
  simp only [← p.denominator_product S w y, mul_assoc,← mul_sum, q.push S w (Ψ y)]
  rw [mul_div_cancel_left₀ _ hd.ne',eq_div_iff hd.ne',mul_comm,denominator,sum_mul]
  exact sum_congr rfl (fun x hx => by rw [he x hx])

end PairCondition.Frame

#print axioms PairCondition.Frame.mem_values
#print axioms PairCondition.Frame.atom_total
#print axioms PairCondition.Frame.marginal_total
#print axioms PairCondition.Frame.marginal_pos
#print axioms PairCondition.Frame.mem_support
#print axioms PairCondition.Frame.support_image
#print axioms PairCondition.Frame.weight_total
#print axioms PairCondition.Frame.law_total
#print axioms PairCondition.Frame.push
#print axioms PairCondition.Frame.disintegrate
#print axioms PairCondition.Frame.normalized_eq
