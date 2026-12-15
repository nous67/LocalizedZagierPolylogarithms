import FreeUnits
import ProductFibers

/-!
# Density of units in a modulus supported on rough labels

Look inside the fiber of 1 modulo the sum of the full modulus and its
small part. A nonunit in this fiber must vanish at a prime of a frozen
value. Each such prime removes at most a fraction 1/W of all residues.
No assumptions on squarefreeness or distinctness of the values are used.
-/
noncomputable section
open NumberField Finset IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical
namespace UnitRatio

variable {F : Type} [Field F] [NumberField F] {f D P : Ideal (𝓞 F)}

theorem fiber_count {R S : Type*} [CommRing R] [CommRing S] [Fintype R] [Fintype S]
    (q : R →+* S) (hq : Function.Surjective q) (v : S) :
    (univ.filter fun x => q x = v).card * Fintype.card S = Fintype.card R := by
  have eq (u : S) : (univ.filter fun x => q x = u).card =
      (univ.filter fun x => q x = v).card := by
    obtain ⟨a,ha⟩ : ∃ a, q a = v - u := hq _
    refine card_bij' (fun x _ => x + a) (fun x _ => x - a) ?_ ?_
      (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _)
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by rw [map_add q x a, (mem_filter.mp hx).2, ha]; abel⟩
    · intro x hx
      exact mem_filter.mpr ⟨mem_univ _, by rw [map_sub q x a, (mem_filter.mp hx).2, ha]; abel⟩
  rw [← card_univ (α := R),
    card_eq_sum_card_fiberwise (s := univ) (f := q) (t := univ) (fun _ _ => mem_univ _)]
  rw [sum_congr rfl (fun b _ => eq b), sum_const, card_univ, smul_eq_mul, mul_comm]

theorem fiber [Fintype (𝓞 F ⧸ f)] (h : f ≤ D) (v : 𝓞 F ⧸ D) :
    (univ.filter fun x => Ideal.Quotient.factor h x = v).card * Ideal.absNorm D =
      Ideal.absNorm f := by
  letI : Finite (𝓞 F ⧸ D) := Finite.of_surjective _ (Ideal.Quotient.factor_surjective h)
  letI := Fintype.ofFinite (𝓞 F ⧸ D)
  change _ * Nat.card (𝓞 F ⧸ D) = Nat.card (𝓞 F ⧸ f)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact fiber_count _ (Ideal.Quotient.factor_surjective h) v

def bad [Fintype (𝓞 F ⧸ f)] (p : Ideal (𝓞 F)) :=
  univ.filter fun x : 𝓞 F ⧸ f => ∃ y : 𝓞 F, Ideal.Quotient.mk f y = x ∧ y ∈ p

theorem bad_card [Fintype (𝓞 F ⧸ f)] (h : f ≤ P) :
    (bad (f := f) P).card * Ideal.absNorm P ≤ Ideal.absNorm f := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) (fiber h 0).le
  intro x hx
  obtain ⟨y,rfl,hy⟩ := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _, by rw [Ideal.Quotient.factor_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hy⟩

def large (f P : Ideal (𝓞 F)) :=
  (normalizedFactors P).toFinset.filter (fun p => f ≤ p)

theorem cover [Fintype (𝓞 F ⧸ f)] (hf : f ∣ D * P) (hP : P ≠ 0) :
    (univ.filter fun x => Ideal.Quotient.factor (show f ≤ f ⊔ D from le_sup_left) x = 1) ⊆
      univ.image (Units.val : (𝓞 F ⧸ f)ˣ → _) ∪ (large f P).biUnion (bad (f := f)) := by
  intro x hx
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases hu : IsUnit (Ideal.Quotient.mk f y)
  · obtain ⟨a,ha⟩ := hu
    exact mem_union_left _ (mem_image.mpr ⟨a,mem_univ _,ha⟩)
  obtain ⟨p,hp,hy⟩ := FreeUnits.meeting (g := f) (x := y)
    (fun h => hu (ScreenPrune.quotient_unit _ _ h.symm))
  have hdiv := p.prime.dvd_or_dvd (dvd_trans (Ideal.dvd_iff_le.mpr hp) hf)
  have hpP : p.asIdeal ∣ P := by
    apply hdiv.resolve_left
    intro hd
    have hle := sup_le hp (Ideal.dvd_iff_le.mp hd)
    have h1 := (mem_filter.mp hx).2
    rw [Ideal.Quotient.factor_mk] at h1
    have hz := congrArg (Ideal.Quotient.factor hle) h1
    rw [Ideal.Quotient.factor_mk, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr hy] at hz
    exact zero_ne_one hz
  exact mem_union_right _ (mem_biUnion.mpr ⟨p.asIdeal,mem_filter.mpr
    ⟨Multiset.mem_toFinset.mpr ((mem_normalizedFactors_iff hP).mpr ⟨p.prime,hpP⟩),hp⟩,
    mem_filter.mpr ⟨mem_univ _,y,rfl,hy⟩⟩)


private theorem numerics {a b u n x w c : ℝ} (hx : 0 ≤ x) (hw : 0 < w) (hn : 0 ≤ n)
    (ha : n ≤ a*x) (hab : a ≤ u + b) (hb : b*w ≤ c*n) (hc : c*2*x ≤ w) :
    n ≤ 2*x*u := by
  have h₁ : b*2*x ≤ n := by
    apply le_of_mul_le_mul_right _ hw
    calc
      b*2*x*w = (b*w)*2*x := by ring
      _ ≤ c*n*2*x := by gcongr
      _ = c*2*x*n := by ring
      _ ≤ w*n := mul_le_mul_of_nonneg_right hc hn
      _ = n*w := mul_comm _ _
  linarith only [ha.trans (mul_le_mul_of_nonneg_right hab hx),h₁]

variable {W X : ℝ}

theorem estimate (hf : f ∣ D * P) (hD : D ≠ ⊥) (hP : P ≠ 0)
    (hn : (Ideal.absNorm D : ℝ) ≤ X) (hW : 0 < W)
    (hr : ∀ p ∈ large f P, W ≤ (Ideal.absNorm p : ℝ))
    (hs : ((large f P).card : ℝ) * 2 * X ≤ W) :
    (Ideal.absNorm f : ℝ) / Nat.card (𝓞 F ⧸ f)ˣ ≤ 2 * X := by
  have hf0 : f ≠ ⊥ := ne_zero_of_dvd_ne_zero (mul_ne_zero hD hP) hf
  letI : Finite (𝓞 F ⧸ f) := Ideal.finiteQuotientOfFreeOfNeBot f hf0
  letI := Fintype.ofFinite (𝓞 F ⧸ f)
  let A := univ.filter fun x => Ideal.Quotient.factor (show f ≤ f ⊔ D from le_sup_left) x = 1
  let B := (large f P).biUnion (bad (f := f))
  have hd : Ideal.absNorm (f ⊔ D) ≤ Ideal.absNorm D :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hD))
      (Ideal.absNorm_dvd_absNorm_of_le le_sup_right)
  have ha : (Ideal.absNorm f : ℝ) ≤ A.card*X := by
    have he : A.card * Ideal.absNorm (f ⊔ D) = Ideal.absNorm f :=
      fiber (show f ≤ f ⊔ D from le_sup_left) 1
    rw [← he,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hd).trans hn) (by positivity)
  have hab : A.card ≤ Fintype.card (𝓞 F ⧸ f)ˣ + B.card := by
    have hh := (card_le_card (cover hf hP)).trans (card_union_le _ _)
    rw [card_image_of_injective _ Units.val_injective,card_univ] at hh
    exact hh
  have hb : (B.card : ℝ)*W ≤ (large f P).card*(Ideal.absNorm f : ℝ) := by
    have hbc : B.card ≤ ∑ p ∈ large f P, (bad (f := f) p).card := card_biUnion_le
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbc) hW.le).trans ?_
    rw [Nat.cast_sum, sum_mul]
    calc
      _ ≤ ∑ _p ∈ large f P, (Ideal.absNorm f : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        refine (mul_le_mul_of_nonneg_left (hr p hp) (by positivity)).trans ?_
        exact_mod_cast bad_card (mem_filter.mp hp).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  rw [Nat.card_eq_fintype_card, div_le_iff₀ (by positivity)]
  exact numerics ((Nat.cast_nonneg _).trans hn) hW (Nat.cast_nonneg _) ha
    (by exact_mod_cast hab) hb hs

theorem bound {C : Type*} {T : Finset C} {z : C → 𝓞 F} {K : ℕ}
    (hf : f ∣ D * ∏ j ∈ T, Ideal.span {z j}) (hD : D ≠ ⊥)
    (hn : (Ideal.absNorm D : ℝ) ≤ X) (hW : 1 < W)
    (hz : ∀ j ∈ T, z j ≠ 0) (hr : ∀ j ∈ T, RoughPrime.rough F W (z j))
    (hk : ∀ j ∈ T, ProductFibers.omega (Ideal.span {z j}) ≤ K)
    (hs : (T.card : ℝ) * K * 2 * X ≤ W) :
    (Ideal.absNorm f : ℝ) / Nat.card (𝓞 F ⧸ f)ˣ ≤ 2 * X := by
  let Z : C → Ideal (𝓞 F) := fun j => Ideal.span {z j}
  let Q := ∏ j ∈ T, Z j
  have hZ : ∀ j ∈ T, Z j ≠ 0 := fun j hj => mt Ideal.span_singleton_eq_bot.mp (hz j hj)
  have hQ : Q ≠ 0 := prod_ne_zero_iff.mpr hZ
  have hw : 0 < W := zero_lt_one.trans hW
  refine estimate (P := Q) hf hD hQ hn hw ?_ ?_
  · intro p hp
    obtain ⟨hpr,hd⟩ := (mem_normalizedFactors_iff hQ).mp
      (Multiset.mem_toFinset.mp (mem_filter.mp hp).1)
    obtain ⟨j,hj,hdj⟩ := (hpr.dvd_finset_prod_iff Z).mp hd
    let q : RoughPrime.Pr F := ⟨p,Ideal.isPrime_of_prime hpr,hpr.ne_zero⟩
    have hx := (Ideal.span_singleton_le_iff_mem p).mp (Ideal.dvd_iff_le.mp hdj)
    exact le_of_not_ge fun hle => hr j hj q ((SingularProduct.mem_primesUpTo F hw q).mpr hle) hx
  · have hcount : (large f Q).card ≤ T.card * K := by
      calc
        _ ≤ ProductFibers.omega Q := (card_filter_le _ _).trans (Multiset.toFinset_card_le _)
        _ = ∑ j ∈ T, ProductFibers.omega (Z j) := ProductFibers.omega_prod T Z hZ
        _ ≤ ∑ _j ∈ T, K := sum_le_sum hk
        _ = T.card * K := by rw [sum_const, smul_eq_mul]
    have hx := (Nat.cast_nonneg _).trans hn
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show ((large f Q).card : ℝ) ≤ T.card * (K : ℝ) by exact_mod_cast hcount)
        (by norm_num)) hx) hs

end UnitRatio

#print axioms UnitRatio.fiber_count
#print axioms UnitRatio.fiber
#print axioms UnitRatio.bad_card
#print axioms UnitRatio.cover
#print axioms UnitRatio.estimate
#print axioms UnitRatio.bound
