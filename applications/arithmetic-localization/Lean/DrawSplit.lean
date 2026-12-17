import SeparatedAtoms
import BilinearDraw

/-! Reindexing a product of independent positions and cutting off
any prescribed number of positions for the short sum in §6. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

variable {D : I → Draw F} {x : Draw F} {P : ℝ}

def Represents (x : Draw F) (D : I → Draw F) :=
  ∃ e : x.ι ≃ Sample D, (∀ b, x.m b = (product D).m (e b)) ∧
    ∀ b, x.w b = (product D).w (e b)

omit [NumberField F] in
theorem Represents.atom (he : Represents x D) (h : Apart D) (hp : ∀ i, IdealAtom (D i) P) :
    Trial.Atom x (P^Fintype.card I) := by
  obtain ⟨e,hm,hw⟩ := he
  obtain ⟨hu,hf⟩ := Factors.atom h hp
  constructor
  · simp_rw [hw]
    exact (e.sum_comp (fun b => ‖(product D).w b‖)).trans_le hu
  · intro i
    have hh := hf (e i)
    rw [sum_filter] at hh ⊢
    simp_rw [hw,hm]
    exact (e.sum_comp (fun b => if (product D).m (e i) = (product D).m b
      then ‖(product D).w b‖ else 0)).trans_le hh

def sub (D : I → Draw F) (p : I → Prop) (i : Subtype p) := D i.val

omit [NumberField F] [Fintype I] in
theorem Apart.sub (h : Apart D) (p : I → Prop) : Apart (Factors.sub D p) :=
  fun i j hn => h i.val j.val (fun he => hn (Subtype.ext he))

set_option maxHeartbeats 480000 in
theorem Represents.cut (he : Represents x D) (p : I → Prop) (a : 𝓞 F)
    (α : UnitAddTorus (Axis F)) :
    x.poly a α = Inverse.wave (product (sub D p)) (product (sub D (fun i => ¬p i))) a α := by
  obtain ⟨e,hm,hw⟩ := he
  let e' : x.ι ≃ (product (sub D p)).ι × (product (sub D (fun i => ¬p i))).ι :=
    e.trans (Equiv.piEquivPiSubtypeProd p (fun i => (D i).ι))
  have hm' (b : x.ι) : x.m b =
      (product (sub D p)).m (e' b).1 * (product (sub D (fun i => ¬p i))).m (e' b).2 :=
    (hm b).trans (Fintype.prod_subtype_mul_prod_subtype p (fun i => (D i).m (e b i))).symm
  have hw' (b : x.ι) : x.w b =
      (product (sub D p)).w (e' b).1 * (product (sub D (fun i => ¬p i))).w (e' b).2 :=
    (hw b).trans (Fintype.prod_subtype_mul_prod_subtype p (fun i => (D i).w (e b i))).symm
  unfold Draw.poly WeightFive.FourierCount.poly Inverse.wave
  refine Fintype.sum_equiv e' _ _ fun b => ?_
  simp only [hw',hm',← mul_assoc a]

theorem cut_size {k : ℕ} (hk : k ≤ Fintype.card I) :
    ∃ p : I → Prop, Fintype.card (Subtype p) + k = Fintype.card I ∧
      Fintype.card {i // ¬p i} = k := by
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (show k ≤ (univ : Finset I).card by simpa)
  have aux (p : I → Prop) (hc : Fintype.card {i // ¬p i} = k) :
      Fintype.card (Subtype p) + k = Fintype.card I ∧ Fintype.card {i // ¬p i} = k := by
    refine ⟨?_,hc⟩
    rw [Fintype.card_subtype_compl p] at hc
    rw [← hc]
    exact Nat.add_sub_of_le (Fintype.card_le_of_injective
      (Subtype.val : Subtype p → I) Subtype.val_injective)
  exact ⟨_,aux (fun i => i ∉ s) (by simp [hs])⟩

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.Represents.atom
#print axioms ArithmeticLocalization.Frequency.Factors.Represents.cut
#print axioms ArithmeticLocalization.Frequency.Factors.cut_size
