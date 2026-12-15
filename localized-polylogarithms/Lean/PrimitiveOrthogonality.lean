import Mathlib

/-!
# Distinct primitive conductors

The lcm of two integral moduli is their intersection as ideals.
On this quotient, a character of one primitive conductor can be
separated from a second by a unit which is trivial on the other
modulus. The kernel lift is a two-congruence Chinese remainder
argument for arbitrary commutative rings. A surjection from a finite
ring lifts units via idempotent powers. This gives the existence and
uniqueness of a primitive conductor for every finite residue ring.
-/

noncomputable section
open scoped ComplexConjugate
open Ideal
namespace PrimitiveOrthogonality

variable {R : Type*} [CommRing R] {I J : Ideal R}

/-- On units the character detects the kernel of every strictly
coarser reduction. -/
def Primitive (χ : MulChar (R ⧸ I) ℂ) : Prop :=
  ∀ (K : Ideal R) (h : I < K), ∃ u : (R ⧸ I)ˣ,
    Ideal.Quotient.factor h.le (u : R ⧸ I) = 1 ∧ χ (u : R ⧸ I) ≠ 1

/-- Joint injectivity of the two reductions. -/
theorem ext_inf {x y : R ⧸ (I ⊓ J)}
    (h₁ : Ideal.Quotient.factor inf_le_left x = Ideal.Quotient.factor inf_le_left y)
    (h₂ : Ideal.Quotient.factor inf_le_right x = Ideal.Quotient.factor inf_le_right y) :
    x = y := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  simp only [Ideal.Quotient.factor_mk, Ideal.Quotient.eq,Ideal.mem_inf] at *
  exact ⟨h₁,h₂⟩

/-- Simultaneous lift of a pair of classes agreeing modulo the sum. -/
theorem lift_pair (x : R ⧸ I) (y : R ⧸ J)
    (h : Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J) x =
         Ideal.Quotient.factor le_sup_right y) :
    ∃ z : R ⧸ (I ⊓ J), Ideal.Quotient.factor inf_le_left z = x ∧
                        Ideal.Quotient.factor inf_le_right z = y := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.factor_mk,Ideal.Quotient.eq] at h
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp h
  refine ⟨Ideal.Quotient.mk _ (b + q), ?_, ?_⟩
  · rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq,show b+q-a = -p by
      linear_combination he]
    exact I.neg_mem hp
  · rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq,add_sub_cancel_left]
    exact hq

/-- The two unit groups have the expected fiber product even if the
two ideals have common prime factors. -/
theorem lift_units (x : (R ⧸ I)ˣ) (y : (R ⧸ J)ˣ)
    (h : Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J) x.val =
         Ideal.Quotient.factor le_sup_right y.val) :
    ∃ z : (R ⧸ (I ⊓ J))ˣ, Ideal.Quotient.factor inf_le_left z.val = x.val ∧
                            Ideal.Quotient.factor inf_le_right z.val = y.val := by
  have hu : Units.map (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J)).toMonoidHom x =
            Units.map (Ideal.Quotient.factor le_sup_right).toMonoidHom y := Units.ext h
  have hv := congrArg Inv.inv hu
  rw [← map_inv,← map_inv] at hv
  obtain ⟨z,hx,hy⟩ := lift_pair x.val y.val h
  obtain ⟨w,hwx,hwy⟩ := lift_pair x⁻¹.val y⁻¹.val (congrArg Units.val hv)
  have hz : z*w = 1 := by
    apply ext_inf
    · rw [map_mul,hx,hwx,map_one]; simp
    · rw [map_mul,hy,hwy,map_one]; simp
  exact ⟨⟨z,w,hz,(mul_comm _ _).trans hz⟩,hx,hy⟩

variable (χ : MulChar (R ⧸ I) ℂ) (ψ : MulChar (R ⧸ J) ℂ)

def pair (x : R ⧸ (I ⊓ J)) : ℂ :=
  χ (Ideal.Quotient.factor inf_le_left x) * conj (ψ (Ideal.Quotient.factor inf_le_right x))

theorem pair_mk (x : R) :
    pair χ ψ (Ideal.Quotient.mk (I ⊓ J) x) = χ (Ideal.Quotient.mk I x) *
      conj (ψ (Ideal.Quotient.mk J x)) := by
  simp only [pair,Ideal.Quotient.factor_mk]

theorem pair_mul (x y : R ⧸ (I ⊓ J)) :
    pair χ ψ (x*y) = pair χ ψ x * pair χ ψ y := by
  simp only [pair,map_mul]
  ring

theorem pair_one : pair χ ψ 1 = 1 := by simp [pair]

theorem nontrivial (hχ : Primitive χ) (hψ : Primitive ψ) (hij : I ≠ J) :
    ∃ u : (R ⧸ (I ⊓ J))ˣ, pair χ ψ u.val ≠ 1 := by
  by_cases h : I < I ⊔ J
  · obtain ⟨x,hx,hne⟩ := hχ _ h
    obtain ⟨z,hz,hz'⟩ := lift_units x (1 : (R ⧸ J)ˣ) (by rw [hx, Units.val_one,map_one])
    exact ⟨z, by simpa [pair,hz,hz'] using hne⟩
  · have h' : J < I ⊔ J := by
      apply lt_of_le_of_ne le_sup_right
      intro hj
      exact hij ((eq_of_le_of_not_lt le_sup_left h).trans hj.symm)
    obtain ⟨y,hy,hne⟩ := hψ _ h'
    obtain ⟨z,hz,hz'⟩ := lift_units (1 : (R ⧸ I)ˣ) y (by rw [hy, Units.val_one,map_one])
    refine ⟨z,fun he => hne ?_⟩
    simpa [pair,hz,hz'] using congrArg (fun x : ℂ => conj x) he

theorem twist (hχ : Primitive χ) (hψ : Primitive ψ) (hij : I ≠ J) :
    ∃ (u : (R ⧸ (I ⊓ J))ˣ) (c : ℂ), c ≠ 1 ∧ ∀ x, pair χ ψ (↑u * x) = c * pair χ ψ x := by
  obtain ⟨u,hu⟩ := nontrivial χ ψ hχ hψ hij
  exact ⟨u,_,hu,pair_mul χ ψ u.val⟩

theorem orthogonal [Fintype (R ⧸ (I ⊓ J))ˣ]
    (hχ : Primitive χ) (hψ : Primitive ψ) (hij : I ≠ J) :
    ∑ u : (R ⧸ (I ⊓ J))ˣ, pair χ ψ u.val = 0 := by
  obtain ⟨u,c,hc,ht⟩ := twist χ ψ hχ hψ hij
  apply eq_zero_of_mul_eq_self_left hc
  rw [Finset.mul_sum]
  simp_rw [← ht]
  exact Equiv.sum_comp (Equiv.mulLeft u) (fun z => pair χ ψ z.val)

theorem norm_le_one {S : Type*} [CommRing S] [Finite S] (φ : MulChar S ℂ) (x : S) :
    ‖φ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · letI := Fintype.ofFinite Sˣ
    have hu : hx.unit ^ Fintype.card Sˣ = 1 := pow_card_eq_one
    have hpow : x ^ Fintype.card Sˣ = 1 := by
      simpa only [Units.val_pow_eq_pow_val,Units.val_one,IsUnit.unit_spec] using congrArg Units.val hu
    have h : (φ x) ^ Fintype.card Sˣ = 1 := by rw [← map_pow,hpow,map_one]
    exact (Complex.norm_eq_one_of_pow_eq_one h Fintype.card_ne_zero).le
  · simp [φ.map_nonunit hx]

theorem pair_norm_le [Finite (R ⧸ I)] [Finite (R ⧸ J)] (x : R ⧸ (I ⊓ J)) :
    ‖pair χ ψ x‖ ≤ 1 := by
  rw [pair,norm_mul,RCLike.norm_conj]
  exact mul_le_one₀ (norm_le_one χ _) (norm_nonneg _) (norm_le_one ψ _)

end PrimitiveOrthogonality

namespace PrimitiveOrthogonality

variable {R S : Type*} [CommRing R] [CommRing S] {I J K : Ideal R}

/-- A positive power in any finite commutative ring is idempotent. -/
theorem idempotent_power [Finite R] (x : R) :
    ∃ n : ℕ, 0 < n ∧ x^n * x^n = x^n := by
  obtain ⟨a,b,hab,h⟩ : ∃ a b : ℕ, a < b ∧ x^a = x^b := by
    obtain ⟨a,b,hab,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => x^n)
    rcases lt_or_gt_of_ne hab with hlt|hgt
    · exact ⟨a,b,hlt,h⟩
    · exact ⟨b,a,hgt,h.symm⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hab.le
  have hm : 0 < m := by omega
  have ht : x^a * x^m = x^a := by rw [← pow_add,h.symm]
  have hp (k : ℕ) : x^a * x^(m*k) = x^a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,pow_add,← mul_assoc,ih,ht]
  have hle : a ≤ m*(a+1) := by nlinarith
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨m*(a+1),by positivity,?_⟩
  nth_rw 1 [hu]
  rw [pow_add,mul_comm (x ^ a),mul_assoc,hp,←pow_add,add_comm,←hu]

/-- Every surjection from a finite commutative ring induces a surjection
on units. A lift of the inverse gives an element mapping to one. An
idempotent power of that element splits off the defective summand. -/
theorem units_surjective [Finite R] (f : R →+* S) (hf : Function.Surjective f) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  intro u
  obtain ⟨x,hx⟩ := hf u.val
  obtain ⟨y,hy⟩ := hf u⁻¹.val
  obtain ⟨n,hn,he⟩ := idempotent_power (x*y)
  let e := (x*y)^n
  have hfe : f e = 1 := by simp [e,map_pow,map_mul,hx,hy]
  let z := y * (x*y)^(n-1)
  have h : x*z = e := by
    unfold z e
    rw [← mul_assoc, ←pow_succ',Nat.sub_add_cancel hn]
  have hunit : (x*e + (1-e)) * (z*e + (1-e)) = 1 := by
    change e*e = e at he
    calc
      _ = x*z*(e*e) + x*(e-e*e) + z*(e-e*e) + (1-e-e+e*e) := by ring
      _ = _ := by rw [he,h,he]; ring
  refine ⟨⟨_,_,hunit,(mul_comm _ _).trans hunit⟩, Units.ext ?_⟩
  change f (x*e + (1-e)) = u.val
  simp [hx,hfe]

theorem reduce_surjective [Finite (R ⧸ I)] (h : I ≤ J) :
    Function.Surjective (Units.map (Ideal.Quotient.factor h).toMonoidHom) :=
  units_surjective _ (Ideal.Quotient.factor_surjective h)

/-- Factoring means agreeing on units with the reduction of a character
at the coarser modulus. The two zero extensions need not agree on nonunits. -/
def Factors (χ : MulChar (R ⧸ I) ℂ) (h : I ≤ J) (ψ : MulChar (R ⧸ J) ℂ) :=
  ∀ x : (R ⧸ I)ˣ, χ x.val = ψ (Ideal.Quotient.factor h x.val)

theorem factors_iff [Finite (R ⧸ I)] (χ : MulChar (R ⧸ I) ℂ) (h : I ≤ J) :
    (∃ ψ, Factors χ h ψ) ↔ (∀ u : (R ⧸ I)ˣ,
      Ideal.Quotient.factor h u.val = 1 → χ u.val = 1) := by
  constructor
  · rintro ⟨ψ,hψ⟩ u hu
    rw [hψ,hu,map_one]
  intro hc
  let q := Units.map (Ideal.Quotient.factor h).toMonoidHom
  have hk : q.ker ≤ χ.toUnitHom.ker := by
    intro u hu
    apply MonoidHom.mem_ker.mpr
    exact Units.ext (hc u (congrArg Units.val (MonoidHom.mem_ker.mp hu)))
  let p := MonoidHom.liftOfSurjective q (reduce_surjective h) ⟨_,hk⟩
  have hp : p.comp q = χ.toUnitHom := MonoidHom.liftOfRightInverse_comp ..
  refine ⟨MulChar.ofUnitHom p,fun u => ?_⟩
  change χ u.val = MulChar.ofUnitHom p (q u).val
  rw [MulChar.ofUnitHom_coe,← MonoidHom.comp_apply,hp,MulChar.coe_toUnitHom]

theorem primitive_iff [Finite (R ⧸ I)] (χ : MulChar (R ⧸ I) ℂ) :
    Primitive χ ↔ ∀ J (h : I < J), ¬ ∃ ψ, Factors χ h.le ψ := by
  simp only [Primitive, factors_iff, _root_.not_imp, not_forall]

theorem Factors.trans {χ : MulChar (R ⧸ I) ℂ} {ψ : MulChar (R ⧸ J) ℂ}
    {φ : MulChar (R ⧸ K) ℂ} {h : I ≤ J} {k : J ≤ K}
    (hχ : Factors χ h ψ) (hψ : Factors ψ k φ) :
    Factors χ (h.trans k) φ := by
  intro x
  have h₁ := hψ (Units.map (Ideal.Quotient.factor h).toMonoidHom x)
  change ψ (Ideal.Quotient.factor h x.val) =
    φ (Ideal.Quotient.factor k (Ideal.Quotient.factor h x.val)) at h₁
  rw [hχ, h₁, Ideal.Quotient.factor_comp_apply]


/-- Any primitive factor is a divisor of every other modulus through
which the original character factors. -/
theorem least [Finite (R ⧸ I)] {χ : MulChar (R ⧸ I) ℂ}
    {ψ : MulChar (R ⧸ J) ℂ} {φ : MulChar (R ⧸ K) ℂ} {h : I ≤ J} {k : I ≤ K}
    (hp : Primitive ψ) (hψ : Factors χ h ψ) (hφ : Factors χ k φ) : K ≤ J := by
  by_contra hn
  have hlt : J < J ⊔ K := lt_of_le_of_ne le_sup_left fun e => hn (e.symm ▸ le_sup_right)
  obtain ⟨v,hv,hne⟩ := hp _ hlt
  obtain ⟨w,hw₁,hw₂⟩ := lift_units v (1 : (R ⧸ K)ˣ) (by rw [hv,Units.val_one,map_one])
  obtain ⟨x,hx⟩ := reduce_surjective (le_inf h k) w
  have hx' : Ideal.Quotient.factor (le_inf h k) x.val = w.val := congrArg Units.val hx
  have hh := (hψ x).symm.trans (hφ x)
  rw [← Ideal.Quotient.factor_comp_apply (le_inf h k) inf_le_left,
      ← Ideal.Quotient.factor_comp_apply (le_inf h k) inf_le_right,hx',hw₁,hw₂,
      Units.val_one,map_one] at hh
  exact hne hh

theorem unique_level [Finite (R ⧸ I)] {χ : MulChar (R ⧸ I) ℂ}
    {ψ : MulChar (R ⧸ J) ℂ} {φ : MulChar (R ⧸ K) ℂ} {h : I ≤ J} {k : I ≤ K}
    (hp : Primitive ψ) (hq : Primitive φ)
    (hψ : Factors χ h ψ) (hφ : Factors χ k φ) : J = K :=
  le_antisymm (least hq hφ hψ) (least hp hψ hφ)

theorem unique_character [Finite (R ⧸ I)] {χ : MulChar (R ⧸ I) ℂ}
    {ψ φ : MulChar (R ⧸ J) ℂ} {h : I ≤ J}
    (hψ : Factors χ h ψ) (hφ : Factors χ h φ) : ψ = φ := by
  refine MulChar.equivToUnitHom.injective ?_
  ext u
  obtain ⟨x,rfl⟩ := reduce_surjective h u
  exact (hψ x).symm.trans (hφ x)

theorem finite_levels [Finite (R ⧸ I)] : {J : Ideal R | I ≤ J}.Finite := by
  let f : Set (R ⧸ I) → Set R := fun s => Ideal.Quotient.mk I ⁻¹' s
  have hf : (Set.range f).Finite := Set.finite_range f
  have h : {J : Ideal R | I ≤ J} ⊆ SetLike.coe ⁻¹' Set.range f := by
    intro J hJ
    refine ⟨Ideal.Quotient.mk I '' (J : Set R), ?_⟩
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      have hs : y-x ∈ J := hJ (Ideal.Quotient.eq.mp hxy)
      simpa using J.sub_mem hy hs
    · exact fun hx => ⟨x,hx,rfl⟩
  exact (hf.preimage SetLike.coe_injective.injOn).subset h

/-- Every complex character at a finite residue ring has a unique
primitive conductor, including the trivial character. -/
theorem conductor [Finite (R ⧸ I)] (χ : MulChar (R ⧸ I) ℂ) :
    ∃! J : Ideal R, ∃ (h : I ≤ J) (ψ : MulChar (R ⧸ J) ℂ),
      Primitive ψ ∧ Factors χ h ψ := by
  let W := {J : Ideal R | ∃ (h : I ≤ J) (ψ : MulChar (R ⧸ J) ℂ), Factors χ h ψ}
  have hW : W.Finite := (finite_levels (I := I)).subset fun _ h => h.choose
  have hw : W.Nonempty := by
    refine ⟨I,le_rfl,χ,?_⟩
    intro x
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective x.val
    rw [← ha,Ideal.Quotient.factor_mk]
  obtain ⟨J,hJ,hmax⟩ := Set.Finite.exists_maximalFor (fun i : Ideal R => i) W hW hw
  obtain ⟨h,ψ,hψ⟩ := hJ
  letI : Finite (R ⧸ J) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective h)
  have hp : Primitive ψ := by
    rw [primitive_iff]
    rintro K k ⟨φ,hφ⟩
    exact k.not_ge (hmax (show K ∈ W from ⟨_,φ,hψ.trans hφ⟩) k.le)
  refine ⟨J,⟨h,ψ,hp,hψ⟩,?_⟩
  rintro K ⟨k,φ,hq,hφ⟩
  exact unique_level hq hp hφ hψ


/-- The common modulus may be any common multiple of the two
conductors if it has finite residue ring. -/
theorem common_orthogonal [Finite (R ⧸ K)] [Fintype (R ⧸ K)ˣ]
    (χ : MulChar (R ⧸ I) ℂ) (ψ : MulChar (R ⧸ J) ℂ)
    (hχ : Primitive χ) (hψ : Primitive ψ) (hij : I ≠ J) (h : K ≤ I) (k : K ≤ J) :
    (∑ u : (R ⧸ K)ˣ, χ (Ideal.Quotient.factor h u.val) *
      conj (ψ (Ideal.Quotient.factor k u.val))) = 0 := by
  let p := Ideal.Quotient.factor (le_inf h k)
  obtain ⟨w,hw⟩ := nontrivial χ ψ hχ hψ hij
  obtain ⟨v,hv⟩ := reduce_surjective (le_inf h k) w
  have hv' : p v.val = w.val := congrArg Units.val hv
  have he (u : (R ⧸ K)ˣ) : χ (Ideal.Quotient.factor h u.val) *
      conj (ψ (Ideal.Quotient.factor k u.val)) = pair χ ψ (p u.val) := by
    rw [pair]
    unfold p
    rw [Ideal.Quotient.factor_comp_apply,Ideal.Quotient.factor_comp_apply]
  simp_rw [he]
  apply eq_zero_of_mul_eq_self_left hw
  rw [Finset.mul_sum,← hv']
  simp_rw [← pair_mul,← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft v) (fun z => pair χ ψ (p z.val))

open NumberField in
/-- Direct specialization to finite places of a number field, with the
modulus an arbitrary nonzero integral ideal. -/
theorem numberField_conductor (F : Type*) [Field F] [NumberField F]
    (M : Ideal (𝓞 F)) (hm : M ≠ ⊥) (χ : MulChar (𝓞 F ⧸ M) ℂ) :
    ∃! J : Ideal (𝓞 F), ∃ (h : M ≤ J) (ψ : MulChar (𝓞 F ⧸ J) ℂ),
      Primitive ψ ∧ Factors χ h ψ := by
  letI : Finite (𝓞 F ⧸ M) := (Ideal.absNorm_ne_zero_iff M).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hm)
  exact conductor χ

end PrimitiveOrthogonality

#print axioms PrimitiveOrthogonality.lift_pair
#print axioms PrimitiveOrthogonality.lift_units
#print axioms PrimitiveOrthogonality.twist
#print axioms PrimitiveOrthogonality.orthogonal
#print axioms PrimitiveOrthogonality.pair_norm_le
#print axioms PrimitiveOrthogonality.units_surjective
#print axioms PrimitiveOrthogonality.primitive_iff
#print axioms PrimitiveOrthogonality.least
#print axioms PrimitiveOrthogonality.unique_character
#print axioms PrimitiveOrthogonality.conductor
#print axioms PrimitiveOrthogonality.common_orthogonal
#print axioms PrimitiveOrthogonality.numberField_conductor
