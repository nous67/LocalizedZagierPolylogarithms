import Mathlib

/-!
# Additive tests on integral symbols

A reference real basis gives coordinates on the ambient regulator.
Only primitive periods must have rational coordinates. This condition
does not prescribe the dimension of their span. A map on the primitive
image first extends additively, then agrees there with a real linear
map constructed using the reference basis.
-/
noncomputable section
open Module
namespace ZagierSplit
set_option maxHeartbeats 1100000
variable {A D I : Type} [AddCommGroup A] [AddCommGroup D]

theorem factor (d : A →+ D) (g : A →+ ℝ) (h : ∀ a, d a = 0 → g a = 0) :
    ∃ L : D →+ ℝ, ∀ a, g a = L (d a) := by
  obtain ⟨s,hs⟩ := d.rangeRestrict_surjective.hasRightInverse
  have hk : d.rangeRestrict.ker ≤ g.ker := fun a ha =>
    h a (congrArg Subtype.val (show d.rangeRestrict a = 0 from ha))
  let q := d.rangeRestrict.liftOfRightInverse s hs ⟨g,hk⟩
  obtain ⟨L,hL⟩ := (Baer.of_divisible ℝ).extension_property_addMonoidHom d.range.subtype
    (fun _ _ he => Subtype.ext he) q
  refine ⟨L,fun a => ?_⟩
  have he : L (d a) = q (d.rangeRestrict a) :=
    DFunLike.congr_fun hL (d.rangeRestrict a)
  rw [he]
  exact (d.rangeRestrict.liftOfRightInverse_comp_apply s hs ⟨g,hk⟩ a).symm

variable [Fintype I]

def RationalOn (d : A →+ D) (p : A →+ (I → ℝ)) (b : Basis I ℝ (I → ℝ)) :=
  ∀ a, d a = 0 → ∀ i, ∃ r : ℚ, b.coord i (p a) = (r:ℝ)

theorem split (d : A →+ D) (p : A →+ (I → ℝ)) (b : Basis I ℝ (I → ℝ))
    (joint : ∀ a, d a = 0 → p a = 0 → a = 0)
    (hr : RationalOn d p b) (L : A →+ ℝ) :
    ∃ (f : D →+ ℝ) (g : Dual ℝ (I → ℝ)), ∀ a, L a = f (d a) + g (p a) := by
  let j := p.comp d.ker.subtype
  have hj : Function.Injective j := by
    intro u v huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact joint _ (by rw [map_sub, show d u.val = 0 from u.property,
      show d v.val = 0 from v.property, sub_zero]) (by rw [map_sub]; exact sub_eq_zero.mpr huv)
  obtain ⟨T,hT⟩ := (Baer.of_divisible ℝ).extension_property_addMonoidHom j hj
    (L.comp d.ker.subtype)
  let g := b.constr ℝ (fun i => T (b i))
  have hagree (a) (ha : d a = 0) : L a = g (p a) := by
    have ht : T (p a) = L a := DFunLike.congr_fun hT (⟨a,ha⟩ : d.ker)
    rw [← ht,← b.sum_repr (p a),map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨q,hq⟩ := hr a ha i
    rw [Basis.coord_apply] at hq
    rw [hq,g.map_smul,show g (b i) = T (b i) from b.constr_basis ℝ _ i,
      Rat.cast_smul_eq_qsmul ℝ, Rat.cast_smul_eq_qsmul ℝ]
    exact T.toRatLinearMap.map_smul q (b i)
  obtain ⟨f,hf⟩ := factor d (L - g.toAddMonoidHom.comp p)
    (fun a ha => sub_eq_zero.mpr (hagree a ha))
  exact ⟨f,g,fun a => sub_eq_iff_eq_add.mp (hf a)⟩

end ZagierSplit
#print axioms ZagierSplit.factor
#print axioms ZagierSplit.split
