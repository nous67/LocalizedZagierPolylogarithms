import OutsideEnergy

/-! A product of separated positions determines the principal ideal
at each position. The product atom estimate therefore only requires
a one-position estimate on the mass of each generator class.
Different positions may have different alphabets. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Factors
variable {F I : Type} [Field F] [NumberField F] [Fintype I]

abbrev Sample (D : I → Draw F) := ∀ i, (D i).ι

def product (D : I → Draw F) : Draw F where
  ι := Sample D
  m x := ∏ i, (D i).m (x i)
  w x := ∏ i, (D i).w (x i)

def Apart (D : I → Draw F) : Prop :=
  ∀ i j, i ≠ j → ∀ x y, IsCoprime ((D i).m x) ((D j).m y)

def IdealAtom (x : Draw F) (P : ℝ) :=
  (∑ i, ‖x.w i‖) ≤ 1 ∧
    ∀ J : Ideal (𝓞 F), (∑ i with Ideal.span {x.m i} = J, ‖x.w i‖) ≤ P

variable {D : I → Draw F} {P : ℝ}

omit [NumberField F] in
theorem recover (h : Apart D) {x y : Sample D}
    (he : (product D).m x = (product D).m y) (i : I) :
    Ideal.span {(D i).m (x i)} = Ideal.span {(D i).m (y i)} := by
  have aux (u v : Sample D) (eq : (product D).m u = (product D).m v) :
      (D i).m (u i) ∣ (D i).m (v i) := by
    have hd : (D i).m (u i) ∣ (product D).m v := by
      rw [← eq]
      exact dvd_prod_of_mem (fun j => (D j).m (u j)) (mem_univ i)
    change (D i).m (u i) ∣ ∏ j, (D j).m (v j) at hd
    rw [← mul_prod_erase _ _ (mem_univ i)] at hd
    exact (IsCoprime.prod_right (fun j hj => h i j (mem_erase.mp hj).1.symm
      (u i) (v j))).dvd_of_dvd_mul_right hd
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr (aux y x he.symm))
    (Ideal.span_singleton_le_span_singleton.mpr (aux x y he))

omit [NumberField F] in
theorem atom (h : Apart D) (hp : ∀ i, IdealAtom (D i) P) :
    Trial.Atom (product D) (P^Fintype.card I) := by
  constructor
  · change (∑ x : Sample D, ‖∏ i, (D i).w (x i)‖) ≤ 1
    simp_rw [norm_prod]
    rw [← Fintype.prod_sum (fun i b => ‖(D i).w b‖)]
    exact prod_le_one (fun i _ => sum_nonneg fun _ _ => norm_nonneg _) (fun i _ => (hp i).1)
  intro x
  let J := fun i => Ideal.span {(D i).m (x i)}
  let f (i : I) (b : (D i).ι) := if Ideal.span {(D i).m b} = J i then ‖(D i).w b‖ else 0
  have hf (i : I) (b : (D i).ι) : 0 ≤ f i b := by unfold f; split <;> simp
  calc
    _ ≤ ∑ y : Sample D, ∏ i, f i (y i) := by
      rw [sum_filter]
      apply sum_le_sum
      intro y _
      split_ifs with he
      · change ‖∏ i, (D i).w (y i)‖ ≤ _
        rw [norm_prod]
        exact le_of_eq (prod_congr rfl fun i _ => (if_pos (recover h he.symm i)).symm)
      · exact prod_nonneg fun i _ => hf i _
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum f).symm
    _ ≤ ∏ _i : I, P := by
      apply prod_le_prod (fun i _ => sum_nonneg fun b _ => hf i b)
      intro i _
      simpa only [f, ← sum_filter] using (hp i).2 (J i)
    _ = _ := by rw [prod_const,card_univ]

end ArithmeticLocalization.Frequency.Factors
#print axioms ArithmeticLocalization.Frequency.Factors.recover
#print axioms ArithmeticLocalization.Frequency.Factors.atom
