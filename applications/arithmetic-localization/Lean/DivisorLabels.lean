import GcdGroups
import PrescribedPrimes

/-! A divisor count separating the original bounded prime support
from the additional factors bounded with multiplicities. -/
noncomputable section
open NumberField Finset Real UniqueFactorizationMonoid SingularProduct Filter
open scoped Classical
set_option maxHeartbeats 2400000
namespace ArithmeticLocalization.Frequency.Lifts
variable {F : Type} [Field F] [NumberField F] {A : 𝓞 F}
    {d e : MainData.Coeff F} {Q : Ideal (𝓞 F)} {J n : ℕ} {X K : ℝ}

theorem choices {ι : Type*} (s : Multiset ι) :
    s.powerset.toFinset.card ≤ (s.card+1)^s.toFinset.card := by
  let T := s.powerset.toFinset
  have le (x : T) : x.val ≤ s := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp x.property)
  let f : T → (↥s.toFinset → Fin (s.card+1)) := fun x i =>
    ⟨x.val.count i.val, Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans
      (Multiset.card_le_card (le x)))⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    rw [Multiset.ext]
    intro i
    by_cases hi : i ∈ s
    · exact congrArg Fin.val (congrFun h ⟨i,Multiset.mem_toFinset.mpr hi⟩)
    have h₁ : i ∉ x.val := fun he => hi (Multiset.mem_of_le (le x) he)
    have h₂ : i ∉ y.val := fun he => hi (Multiset.mem_of_le (le y) he)
    rw [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective f hf

theorem two_parts {ι : Type*} (s t : Multiset ι) :
    (s+t).powerset.toFinset.card ≤ (s.card+1)^s.toFinset.card * 2^t.card := by
  have hs : (s+t).powerset.toFinset ⊆
      (s.powerset.toFinset ×ˢ t.powerset.toFinset).image (fun x => x.1+x.2) := by
    intro x hx
    have he := Multiset.mem_powerset.mp (Multiset.mem_toFinset.mp hx)
    exact mem_image.mpr ⟨(x-t,x ∩ t),mem_product.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr (Multiset.sub_le_iff_le_add.mpr he)),
       Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr Multiset.inter_le_right)⟩,
      Multiset.sub_add_inter _ _⟩
  refine ((card_le_card hs).trans card_image_le).trans ?_
  rw [card_product]
  exact Nat.mul_le_mul (choices s)
    ((Multiset.toFinset_card_le _).trans_eq (Multiset.card_powerset _))

def principal (d : MainData.Coeff F) := Ideal.span {d.a*d.b*d.c}

theorem principal_ne (d : MainData.Coeff F) : principal d ≠ ⊥ :=
  mt Ideal.span_singleton_eq_bot.mp d.ne

theorem support_bound (d : MainData.Coeff F) :
    (normalizedFactors (principal d)).toFinset.card ≤ (Euler.support F d).card := by
  have h : (normalizedFactors (principal d)).toFinset ⊆
      (Euler.support F d).image (fun p => p.asIdeal) := by
    intro q hq
    have hm := Multiset.mem_toFinset.mp hq
    have hp := prime_of_normalized_factor q hm
    let p : Euler.Prime F := ⟨q, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    exact mem_image.mpr ⟨p, (support_iff d p).mpr (dvd_of_mem_normalizedFactors hm),rfl⟩
  exact (card_le_card h).trans card_image_le

theorem count (hq : Q ≠ ⊥) (he : principal e = principal d * Q)
    (ha : Ideal.span {A} ∣ principal e) (hj : (Euler.support F d).card ≤ J) :
    (labels A).card ≤ (ProductFibers.omega (principal d)+1)^J * 2^ProductFibers.omega Q := by
  let M := normalizedFactors (principal e)
  have hs : labels A ⊆ M.powerset.toFinset.image Multiset.prod := by
    intro I hI
    have hd := (mem_filter.mp hI).2.trans ha
    have hn : I ≠ 0 := label_ne hI
    have ht := (dvd_iff_normalizedFactors_le_normalizedFactors hn (principal_ne e)).mp hd
    exact mem_image.mpr ⟨_,Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr ht),
      prod_normalizedFactors_eq_self hn⟩
  refine ((card_le_card hs).trans card_image_le).trans ?_
  unfold M
  rw [he, normalizedFactors_mul (principal_ne d) hq]
  exact (two_parts _ _).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega) ((support_bound d).trans hj)))

end ArithmeticLocalization.Frequency.Lifts
#print axioms ArithmeticLocalization.Frequency.Lifts.count
