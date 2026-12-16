import ZagierSplit
import DirectSymbol

/-! Vector-valued additive tests for the simultaneous boundary argument.
We must split into lower periods coherently in the outstanding log slots.
Splitting point by point would lose their multilinearity. -/
open Module DirectSymbol
open scoped TensorProduct
noncomputable section
namespace ArithmeticLocalization.Local

variable {V : Type} [AddCommGroup V] [Module ℝ V]
  {A D I : Type} [AddCommGroup A] [AddCommGroup D]

private def divisible (V : Type) [AddCommGroup V] [Module ℝ V] : DivisibleBy V ℤ where
  div v n := (n : ℝ)⁻¹ • v
  div_zero _ := by simp
  div_cancel {n} v hn := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_inv_smul₀ (Int.cast_ne_zero.mpr hn)]

theorem factor (d : A →+ D) (g : A →+ V) (h : ∀ a, d a = 0 → g a = 0) :
    ∃ L : D →+ V, ∀ a, g a = L (d a) := by
  letI := divisible V
  obtain ⟨s,hs⟩ := d.rangeRestrict_surjective.hasRightInverse
  have hk : d.rangeRestrict.ker ≤ g.ker := fun a ha =>
    h a (congrArg Subtype.val (show d.rangeRestrict a = 0 from ha))
  let q := d.rangeRestrict.liftOfRightInverse s hs ⟨g,hk⟩
  obtain ⟨L,hL⟩ := (Baer.of_divisible V).extension_property_addMonoidHom d.range.subtype
    (fun _ _ he => Subtype.ext he) q
  refine ⟨L,fun a => ?_⟩
  have he : L (d a) = q (d.rangeRestrict a) :=
    DFunLike.congr_fun hL (d.rangeRestrict a)
  rw [he]
  exact (d.rangeRestrict.liftOfRightInverse_comp_apply s hs ⟨g,hk⟩ a).symm

/-- The basis only controls periods on the kernel, as in ZagierSplit.split. -/
theorem split [Fintype I] (d : A →+ D) (p : A →+ (I → ℝ)) (b : Basis I ℝ (I → ℝ))
    (joint : ∀ a, d a = 0 → p a = 0 → a = 0)
    (hr : ZagierSplit.RationalOn d p b) (L : A →+ V) :
    ∃ (f : D →+ V) (g : (I → ℝ) →ₗ[ℝ] V), ∀ a, L a = f (d a) + g (p a) := by
  letI := divisible V
  letI := Module.compHom V (algebraMap ℚ ℝ)
  let j := p.comp d.ker.subtype
  have hj : Function.Injective j := by
    intro u v huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    exact joint _ (by rw [map_sub, show d u.val = 0 from u.property,
      show d v.val = 0 from v.property, sub_zero]) (by rw [map_sub]; exact sub_eq_zero.mpr huv)
  obtain ⟨T,hT⟩ := (Baer.of_divisible V).extension_property_addMonoidHom j hj
    (L.comp d.ker.subtype)
  let g := b.constr ℝ (fun i => T (b i))
  have hagree (a) (ha : d a = 0) : L a = g (p a) := by
    have ht : T (p a) = L a := DFunLike.congr_fun hT (⟨a,ha⟩ : d.ker)
    rw [← ht,← b.sum_repr (p a),map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨q,hq⟩ := hr a ha i
    rw [Basis.coord_apply] at hq
    rw [hq,g.map_smul,show g (b i) = T (b i) from b.constr_basis ℝ _ i]
    change T ((q:ℝ) • b i) = (q:ℝ) • T (b i)
    rw [Rat.cast_smul_eq_qsmul ℝ]
    exact T.toRatLinearMap.map_smul q (b i)
  obtain ⟨f,hf⟩ := factor d (L - g.toAddMonoidHom.comp p)
    (fun a ha => sub_eq_zero.mpr (hagree a ha))
  exact ⟨f,g,fun a => sub_eq_iff_eq_add.mp (hf a)⟩

variable {F : Type} [Field F]

def extend (l : Additive Fˣ →+ V) : RealLog F →ₗ[ℝ] V :=
  letI := Module.compHom V (algebraMap ℚ ℝ)
  letI : IsScalarTower ℚ ℝ V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  (l.toIntLinearMap.liftBaseChange ℚ).liftBaseChange ℝ

theorem extend_eval (l : Additive Fˣ →+ V) (u : Additive Fˣ) :
    extend l (canonical F u) = l u := by
  letI := Module.compHom V (algebraMap ℚ ℝ)
  change (1 : ℝ) • ((1 : ℚ) • l u) = l u
  rw [one_smul,one_smul]

/-- Extend the final logarithm slot of a tensor test. -/
def curry (L : (A ⊗[ℤ] Additive Fˣ) →+ V) : A →+ (RealLog F →ₗ[ℝ] V) :=
  letI := Module.compHom V (algebraMap ℚ ℝ)
  letI : IsScalarTower ℚ ℝ V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l := fun a => AddMonoidHom.mk' (fun t => L (a ⊗ₜ[ℤ] t))
    (fun x y => by simp only [TensorProduct.tmul_add,map_add])
  AddMonoidHom.mk' (fun a => extend (l a)) (by
    intro a b
    apply TensorProduct.AlgebraTensorModule.ext
    intro r t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.tmul_add,map_add,map_add,hx,hy]
    | tmul q x =>
      change r • (q • L ((a+b) ⊗ₜ[ℤ] x)) =
        r • (q • L (a ⊗ₜ[ℤ] x)) + r • (q • L (b ⊗ₜ[ℤ] x))
      rw [TensorProduct.add_tmul,map_add,smul_add,smul_add])

theorem curry_eval (L : (A ⊗[ℤ] Additive Fˣ) →+ V) (a : A) (t : Additive Fˣ) :
    curry L a (canonical F t) = L (a ⊗ₜ[ℤ] t) :=
  extend_eval (AddMonoidHom.mk' (fun u => L (a ⊗ₜ[ℤ] u))
    (fun x y => by simp only [TensorProduct.tmul_add,map_add])) t

end ArithmeticLocalization.Local
#print axioms ArithmeticLocalization.Local.split
#print axioms ArithmeticLocalization.Local.curry_eval
