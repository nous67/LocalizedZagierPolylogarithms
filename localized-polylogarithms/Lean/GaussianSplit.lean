import Mathlib

/-!
# Prime norms in a fourth cyclotomic field

An integral power basis with minimal polynomial X² + 1 turns a
square root of −1 modulo p into a quotient of norm p. Conversely,
a quotient of prime cardinality recovers such a root. For p congruent
to one modulo four the two opposite roots give different kernels.
-/
noncomputable section
open NumberField IsCyclotomicExtension Polynomial
namespace ZagierGaussian
set_option maxHeartbeats 1800000

variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {4} ℚ K]

private def gaussianBasis : PowerBasis ℤ (𝓞 K) :=
  (show IsPrimitiveRoot (zeta 4 ℚ K) (2^2) from zeta_spec 4 ℚ K).integralPowerBasis

private theorem gaussianMinpoly :
    minpoly ℤ (gaussianBasis K).gen = X^2 + 1 := by
  rw [gaussianBasis,IsPrimitiveRoot.integralPowerBasis_gen,
    ← minpoly.algebraMap_eq (RingOfIntegers.coe_injective (K := K))]
  change minpoly ℤ (zeta 4 ℚ K) = _
  rw [← cyclotomic_eq_minpoly (zeta_spec 4 ℚ K) (by decide)]
  change cyclotomic (2^(1+1)) ℤ = _
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ,add_comm]

private theorem gaussianSq : (gaussianBasis K).gen ^ 2 = -1 := by
  have h := minpoly.aeval ℤ (gaussianBasis K).gen
  rw [gaussianMinpoly,map_add,map_pow,aeval_X,map_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem norm_root (p : ℕ) (hp : p.Prime) (P : Ideal (𝓞 K)) (hP : Ideal.absNorm P = p) :
    ∃ a : ZMod p, a^2 = -1 := by
  have he : Nat.card (𝓞 K ⧸ P) = p := hP
  letI : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (he.trans_ne hp.ne_zero)
  letI := Fintype.ofFinite (𝓞 K ⧸ P)
  let e := ZMod.ringEquivOfPrime (𝓞 K ⧸ P) hp ((Nat.card_eq_fintype_card).symm.trans he)
  let q : 𝓞 K →+* ZMod p := e.symm.toRingHom.comp (Ideal.Quotient.mk P)
  refine ⟨q (gaussianBasis K).gen,?_⟩
  rw [← map_pow,gaussianSq,map_neg,map_one]

private theorem quotient_map {p : ℕ} (a : ZMod p) (ha : a^2 = -1) :
    ∃ q : 𝓞 K →+* ZMod p, q (gaussianBasis K).gen = a := by
  have h : aeval a (minpoly ℤ (gaussianBasis K).gen) = 0 := by
    rw [gaussianMinpoly,map_add,map_pow,aeval_X,map_one,ha,neg_add_cancel]
  exact ⟨((gaussianBasis K).lift a h).toRingHom,(gaussianBasis K).lift_gen a h⟩

omit [IsCyclotomicExtension {4} ℚ K] in
private theorem norm_ker {p : ℕ} [NeZero p] (q : 𝓞 K →+* ZMod p) :
    Ideal.absNorm (RingHom.ker q) = p := by
  have hs : Function.Surjective q := fun a =>
    ⟨a.val,by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  change Nat.card (𝓞 K ⧸ RingHom.ker q) = p
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]

theorem split_exists (p : ℕ) (hp : p.Prime) (h : p % 4 = 1) :
    ∃ P Q : Ideal (𝓞 K), Ideal.absNorm P = p ∧ Ideal.absNorm Q = p ∧ P ≠ Q := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  have hs : a ^ 2 = -1 := by rw [pow_two,← ha]
  have ha0 : a ≠ 0 := by
    intro he
    rw [he] at hs
    simp at hs
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hp' : 2 < p := by have := hp.two_le; omega
    have hn : ¬p ∣ 2 := fun hd => hp'.not_ge (Nat.le_of_dvd (by decide) hd)
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  have hne : a ≠ -a := by
    intro he
    apply mul_ne_zero h2 ha0
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp he
  obtain ⟨q,hq⟩ := quotient_map K a hs
  obtain ⟨r,hr⟩ := quotient_map K (-a) (by rw [neg_sq,hs])
  refine ⟨RingHom.ker q,RingHom.ker r,norm_ker K q,norm_ker K r,?_⟩
  intro he
  have hm : (gaussianBasis K).gen - a.val ∈ RingHom.ker q := by
    rw [RingHom.mem_ker,map_sub,hq,map_natCast,ZMod.natCast_zmod_val,sub_self]
  rw [he,RingHom.mem_ker,map_sub,hr,map_natCast,ZMod.natCast_zmod_val,sub_eq_zero] at hm
  exact hne hm.symm

end ZagierGaussian
#print axioms ZagierGaussian.norm_root
#print axioms ZagierGaussian.split_exists
