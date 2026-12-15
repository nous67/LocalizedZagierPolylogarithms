import RoughPrime
import IdealPacking
import GeneratorBound

/-!
# Multiplicity of rough products of algebraic integers

The same alphabet may be used repeatedly. Each factor ideal divides the
principal ideal of the product. The multiset of all prime factors, with
multiplicity, has size at most k*K, so its submultisets provide at most
2^(k*K) choices per position. Counting independent divisor choices is
an overestimate but keeps exponential dependence on K for fixed k.
-/
noncomputable section
open NumberField Finset IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical
namespace ProductFibers

variable {F : Type} [Field F] [NumberField F]

def omega (I : Ideal (𝓞 F)) : ℕ := (normalizedFactors I).card

theorem norm_le {x : 𝓞 F} {R : ℝ}
    (hb : ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ R) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ R^Module.finrank ℚ F := by
  rw [IdealPacking.norm_eq, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => by positivity) fun w _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hb w.embedding) _

private theorem multiset_norm {W : ℝ} (hW : 0 ≤ W) (s : Multiset (Ideal (𝓞 F)))
    (h : ∀ p ∈ s, W ≤ (Ideal.absNorm p : ℝ)) :
    W^s.card ≤ (Ideal.absNorm s.prod : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons p s ih =>
    rw [Multiset.prod_cons, map_mul, Nat.cast_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h _ (Multiset.mem_cons_self _ _))
      (ih (fun q hq => h q (Multiset.mem_cons_of_mem hq)))
      (pow_nonneg hW _) (Nat.cast_nonneg _)

/-- Bound the total number of prime factors including repeated ones. -/
theorem omega_le {W : ℝ} {K : ℕ} (hW : 1 < W) {x : 𝓞 F}
    (hx : x ≠ 0) (hr : RoughPrime.rough F W x)
    (hb : (Ideal.absNorm (Ideal.span {x}) : ℝ) < W^(K+1)) :
    omega (Ideal.span {x}) ≤ K := by
  have hn : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hx
  have hp : 0 < W := zero_lt_one.trans hW
  have h : ∀ p ∈ normalizedFactors (Ideal.span {x}), W ≤ (Ideal.absNorm p : ℝ) := by
    intro p hmem
    have hpr := prime_of_normalized_factor p hmem
    let P : RoughPrime.Pr F := ⟨p, Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
    have hd := dvd_of_mem_normalizedFactors hmem
    have hxp := (Ideal.span_singleton_le_iff_mem p).mp (Ideal.dvd_iff_le.mp hd)
    exact le_of_not_ge fun hle => hr P ((SingularProduct.mem_primesUpTo F hp P).mpr hle) hxp
  have he := multiset_norm hp.le _ h
  rw [prod_normalizedFactors_eq_self hn] at he
  by_contra! hgt
  exact not_le_of_gt hb ((pow_le_pow_right₀ hW.le hgt).trans he)

theorem omega_prod {ι : Type*} (s : Finset ι) (f : ι → Ideal (𝓞 F))
    (hn : ∀ i ∈ s, f i ≠ 0) :
    omega (∏ i ∈ s, f i) = ∑ i ∈ s, omega (f i) := by
  unfold omega
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty, normalizedFactors_one, Multiset.card_zero]
  | @insert i s hi ih =>
    have hs := fun j (hj : j ∈ s) => hn j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi,
      normalizedFactors_mul (hn i (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hs),
      Multiset.card_add, ih hs]

/-- A divisor of a nonzero ideal is represented by a submultiset of its
prime factors. The finite set D can include all possible elements of the
alphabet whose principal ideal divides the given one. -/
theorem divisors (A : Finset (𝓞 F)) {I : Ideal (𝓞 F)} (hn : I ≠ 0)
    {U : ℕ} (hg : ∀ J : Ideal (𝓞 F), (A.filter (fun x => Ideal.span {x} = J)).card ≤ U) :
    (A.filter fun x => Ideal.span {x} ∣ I).card ≤ U * 2^omega I := by
  let D := (normalizedFactors I).powerset.toFinset
  let J := D.image Multiset.prod
  have hcard : J.card ≤ 2^omega I :=
    card_image_le.trans ((Multiset.toFinset_card_le _).trans_eq (Multiset.card_powerset _))
  refine le_trans (card_le_mul_card_image_of_maps_to
    (f := fun x : 𝓞 F => Ideal.span {x}) (t := J) ?_ U ?_) (Nat.mul_le_mul_left _ hcard)
  · intro x hx
    have hd := (mem_filter.mp hx).2
    have hx' : Ideal.span {x} ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
    exact mem_image.mpr ⟨normalizedFactors (Ideal.span {x}),
      Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
        ((dvd_iff_normalizedFactors_le_normalizedFactors hx' hn).mp hd)),
      prod_normalizedFactors_eq_self hx'⟩
  · intro P _
    apply le_trans _ (hg P)
    exact card_le_card (fun x hx => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩)

/-- Number of ordered product representations, including repetitions. -/
theorem count (A : Finset (𝓞 F)) (k : ℕ) (v : 𝓞 F) {W : ℝ} {K U : ℕ}
    (hW : 1 < W) (h0 : ∀ x ∈ A, x ≠ 0)
    (hr : ∀ x ∈ A, RoughPrime.rough F W x)
    (hb : ∀ x ∈ A, (Ideal.absNorm (Ideal.span {x}) : ℝ) < W^(K+1))
    (hg : ∀ I : Ideal (𝓞 F), (A.filter (fun x => Ideal.span {x} = I)).card ≤ U) :
    (univ.filter fun y : Fin k → A => ∏ i, (y i).val = v).card ≤ (U * 2^(k*K))^k := by
  let S := univ.filter fun y : Fin k → A => ∏ i, (y i).val = v
  change S.card ≤ _
  obtain h|⟨y,hy⟩ := S.eq_empty_or_nonempty
  · rw [h, card_empty]; exact Nat.zero_le _
  let I := Ideal.span {v}
  let f : Fin k → Ideal (𝓞 F) := fun i => Ideal.span {(y i).val}
  have hf : ∀ i ∈ univ, f i ≠ 0 :=
    fun i _ => mt Ideal.span_singleton_eq_bot.mp (h0 _ (y i).property)
  have he : ∏ i, f i = I := (Ideal.prod_span_singleton univ (fun i => (y i).val)).trans
    (congrArg (fun x => Ideal.span {x}) (mem_filter.mp hy).2)
  have hn : I ≠ 0 := he ▸ prod_ne_zero_iff.mpr hf
  have hom : omega I ≤ k*K := by
    rw [← he, omega_prod _ _ hf]
    calc
      _ ≤ ∑ _i : Fin k, K := sum_le_sum fun i _ =>
        omega_le hW (h0 _ (y i).property) (hr _ (y i).property) (hb _ (y i).property)
      _ = k*K := by simp
  let D := A.filter fun x => Ideal.span {x} ∣ I
  have hD : D.card ≤ U * 2^(k*K) :=
    (divisors A hn hg).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hom))
  have hmem (w : S) (j : Fin k) : (w.val j).val ∈ D := by
    refine mem_filter.mpr ⟨(w.val j).property,?_⟩
    have hd := dvd_prod_of_mem (fun i => Ideal.span {(w.val i).val}) (mem_univ j)
    rw [Ideal.prod_span_singleton, (mem_filter.mp w.property).2] at hd
    exact hd
  let e : S → (Fin k → D) := fun w j => ⟨(w.val j).val,hmem w j⟩
  have hinj : Function.Injective e := by
    intro w z hwz
    exact Subtype.ext (funext fun j => Subtype.ext (congrArg (fun r : D => r.val) (congrFun hwz j)))
  have hcard := Fintype.card_le_of_injective e hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard.trans (Nat.pow_le_pow_left hD k)

section Pushforward
variable {Y X : Type*} [DecidableEq X] {k : ℕ}

/-- Total mass is the k-th power of the input mass. -/
theorem total [Fintype X] [Fintype Y] (p : (Fin k → Y) → X) (a : Y → ℝ) :
    ∑ x, Amplification.mass p a x = (∑ y, a y)^k := by
  unfold Amplification.mass
  rw [sum_comm]
  simpa using (Fintype.prod_sum (κ := fun _ : Fin k => Y) (fun _ => a)).symm

theorem total_le [Fintype X] [Fintype Y] (p : (Fin k → Y) → X) (a : Y → ℝ)
    (ha : ∀ y, 0 ≤ a y) (ht : ∑ y, a y ≤ 1) :
    ∑ x, Amplification.mass p a x ≤ 1 := by
  rw [total]
  exact pow_le_one₀ (sum_nonneg fun y _ => ha y) ht

/-- A pointwise upper bound for the actual amplified mass. The product
may land in any finite ambient space, for example an integral-basis cube. -/
theorem mass_le (A : Finset (𝓞 F)) (p : (Fin k → A) → X) (u : X → 𝓞 F)
    (hp : ∀ y, u (p y) = ∏ i, (y i).val)
    {W : ℝ} {K U : ℕ} (hW : 1 < W) (h0 : ∀ x ∈ A, x ≠ 0)
    (hr : ∀ x ∈ A, RoughPrime.rough F W x)
    (hb : ∀ x ∈ A, (Ideal.absNorm (Ideal.span {x}) : ℝ) < W^(K+1))
    (hg : ∀ I : Ideal (𝓞 F), (A.filter (fun x => Ideal.span {x} = I)).card ≤ U)
    (a : A → ℝ) {L : ℝ} (hL : 0 ≤ L) (ha : ∀ y, 0 ≤ a y ∧ a y ≤ L) (x : X) :
    Amplification.mass p a x ≤ ((U:ℝ) * 2^(k*K))^k * L^k := by
  let S := univ.filter fun y => p y = x
  have hc : S.card ≤ (U * 2^(k*K))^k := by
    apply le_trans _ (count A k (u x) hW h0 hr hb hg)
    apply card_le_card
    intro y hy
    have e := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,(hp y).symm.trans (congrArg u e)⟩
  unfold Amplification.mass
  rw [← sum_filter]
  calc
    _ ≤ ∑ _y ∈ S, L^k := by
      apply sum_le_sum
      intro y _
      simpa using (prod_le_prod (s := (univ : Finset (Fin k)))
        (f := fun i => a (y i)) (g := fun _ => L)
        (fun i _ => (ha (y i)).1) (fun i _ => (ha (y i)).2))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hL _)

/-- All generator counts and ideal norm bounds follow from the fixed
archimedean box and the scale inequality. -/
theorem box (A : Finset (𝓞 F)) (p : (Fin k → A) → X) (u : X → 𝓞 F)
    (hp : ∀ y, u (p y) = ∏ i, (y i).val)
    {W l r H : ℝ} {K : ℕ} (hW : 1 < W) (hl : 0 < l) (hr : 0 ≤ r) (hH : 0 < H)
    (hK : (r*H)^Module.finrank ℚ F < W^(K+1))
    (hrough : ∀ x ∈ A, RoughPrime.rough F W x)
    (hbox : ∀ x ∈ A, ∀ σ : F →+* ℂ, l*H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
      ‖σ (algebraMap (𝓞 F) F x)‖ ≤ r*H)
    (a : A → ℝ) {L : ℝ} (hL : 0 ≤ L) (ha : ∀ y, 0 ≤ a y ∧ a y ≤ L) (x : X) :
    Amplification.mass p a x ≤
      (((TileWindow.centers F (r/l) 1 1).card:ℝ) * 2^(k*K))^k * L^k := by
  apply mass_le A p u hp hW _ hrough (fun y hy => (norm_le
    (fun σ => (hbox y hy σ).2)).trans_lt hK) (GeneratorBound.count A hl hr hH hbox)
    a hL ha
  intro y hy he
  have h := (hbox y hy (Classical.arbitrary (F →+* ℂ))).1
  rw [he, map_zero, map_zero, norm_zero] at h
  exact (not_le_of_gt (mul_pos hl hH)) h

end Pushforward
end ProductFibers
#print axioms ProductFibers.norm_le
#print axioms ProductFibers.omega_le
#print axioms ProductFibers.omega_prod
#print axioms ProductFibers.divisors
#print axioms ProductFibers.count
#print axioms ProductFibers.total
#print axioms ProductFibers.total_le
#print axioms ProductFibers.mass_le
#print axioms ProductFibers.box
