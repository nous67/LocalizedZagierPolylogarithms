import ColorVariance
import UnitMixing

/-!
# Packing integral ideals and arbitrary residue classes

Starting from the finite quotient argument of WeightFive.PackingCoset
and WeightFive.IdealPacking, we allow a translated residue class and
an arbitrary upper bound for the field norms of pairwise differences.
The extra term in the maximum is essential for a singleton. The bounds
apply to products of archimedean balls of unequal radii.

The two applications control the centered energy of a multiplicative
convolution and select a coloring simultaneously for finitely many tests.
In the latter we adapt the support estimate of WeightFive.PrimeSupport
and bound the ideal tail using the convergent series at 3/2.
-/
noncomputable section
namespace IdealPacking
open NumberField Finset
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

theorem size (I : Ideal (𝓞 F)) (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 F)} * I) =
      m ^ Module.finrank ℚ F * Ideal.absNorm I := by
  have hm : (m : 𝓞 F) = algebraMap ℤ (𝓞 F) (m : ℤ) := by simp
  rw [map_mul, Ideal.absNorm_span_singleton, hm,
    Algebra.norm_algebraMap_of_basis (Module.Free.chooseBasis ℤ (𝓞 F)),
    ← Module.finrank_eq_card_chooseBasisIndex,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

theorem bound (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (m : ℕ) (hm : 0 < m)
    (S : Finset (𝓞 F)) (hS : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ I)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ Ideal.span {(m : 𝓞 F)} * I → x = y) :
    S.card ≤ m ^ Module.finrank ℚ F := by
  classical
  let J := Ideal.span {(m : 𝓞 F)} * I
  have hpos : 0 < Ideal.absNorm I :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hJ : 0 < Ideal.absNorm J := by
    unfold J
    rw [size]
    positivity
  letI : Finite (𝓞 F ⧸ J) := (Ideal.absNorm_ne_zero_iff J).mp hJ.ne'
  choose r hr using (Ideal.Quotient.mk_surjective (I := I))
  let f : (↥S × (𝓞 F ⧸ I)) → 𝓞 F ⧸ J := fun a =>
    Ideal.Quotient.mk J (a.1.val + r a.2)
  have hi : Function.Injective f := by
    rintro ⟨x,a⟩ ⟨y,b⟩ he
    have h : (x.val + r a) - (y.val + r b) ∈ J := Ideal.Quotient.eq.mp he
    have hd : (x.val + r a) - (y.val + r b) ∈ I := Ideal.mul_le_left h
    have ht := I.sub_mem hd (hS _ x.property _ y.property)
    rw [show (x.val + r a) - (y.val + r b) - (x.val - y.val) = r a - r b by abel] at ht
    have h' := Ideal.Quotient.eq.mpr ht
    rw [hr, hr] at h'
    subst b
    rw [add_sub_add_right_eq_sub] at h
    exact Prod.ext (Subtype.ext (hsep _ x.property _ y.property h)) rfl
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at hc
  change S.card * Ideal.absNorm I ≤ Ideal.absNorm J at hc
  rw [size] at hc
  exact Nat.le_of_mul_le_mul_right hc hpos

/-- Choose the least modulus at which distinct points cannot collide. -/
theorem modulus (d : ℕ) (hd : 0 < d) (N D : ℝ) (hN : 1 ≤ N) (hD : 0 ≤ D) :
    ∃ m : ℕ, 0 < m ∧ D < (m : ℝ)^d * N ∧ (m : ℝ)^d * N ≤ max N (2^d * D) := by
  have ex : ∃ m : ℕ, D < (m : ℝ)^d * N := by
    obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (D))
    obtain ⟨hm1,hm2⟩ := max_lt_iff.mp hm
    refine ⟨m,hm2.trans_le ?_⟩
    calc
      _ = (m : ℝ)^1 := (pow_one _).symm
      _ ≤ (m : ℝ)^d := pow_le_pow_right₀ hm1.le hd
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hN
  let m := Nat.find ex
  have h : D < (m : ℝ)^d * N := Nat.find_spec ex
  have hm : 0 < m := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,Nat.cast_zero,zero_pow hd.ne',zero_mul] at h
    exact not_lt_of_ge (by positivity) h
  refine ⟨m,hm,h,?_⟩
  by_cases h1 : m = 1
  · rw [h1,Nat.cast_one,one_pow,one_mul]
    exact le_max_left _ _
  have hmin : ((m-1 : ℕ) : ℝ)^d * N ≤ D :=
    le_of_not_gt (Nat.find_min ex (show m-1 < m by omega))
  have hb : (m : ℝ) ≤ 2 * ((m-1 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 2*(m-1) by omega)
  calc
    _ ≤ (2 * ((m-1 : ℕ) : ℝ))^d * N :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb d) (by linarith)
    _ = 2^d * (((m-1 : ℕ) : ℝ)^d * N) := by rw [mul_pow,mul_assoc]
    _ ≤ 2^d * D := mul_le_mul_of_nonneg_left hmin (by positivity)
    _ ≤ _ := le_max_right _ _

theorem lower (I : Ideal (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (hi : x ∈ I) :
    Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {x}) := by
  have hp : 0 < Ideal.absNorm (Ideal.span {x}) :=
    Nat.pos_of_ne_zero fun he =>
      hx (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp he))
  exact Nat.le_of_dvd hp (Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem I).mpr hi))

/-- Reduction modulo the least separating multiple of I. -/
theorem pairwise (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (S : Finset (𝓞 F)) (hS : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ I)
    {D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (Ideal.absNorm (Ideal.span {x-y}) : ℝ) ≤ D) :
    (S.card : ℝ) * (Ideal.absNorm I : ℝ) ≤
       max (Ideal.absNorm I : ℝ) (2^Module.finrank ℚ F * D) := by
  have hN : 1 ≤ (Ideal.absNorm I : ℝ) := Nat.one_le_cast.mpr
    (Nat.pos_of_ne_zero fun he => hI (Ideal.absNorm_eq_zero_iff.mp he))
  obtain ⟨m,hm,hlt,hle⟩ := modulus (Module.finrank ℚ F) Module.finrank_pos _ _ hN hD
  have sep : ∀ x ∈ S, ∀ y ∈ S,
      x - y ∈ Ideal.span {(m : 𝓞 F)} * I → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have hlow := lower _ (sub_ne_zero.mpr hne) hxy
    rw [size] at hlow
    apply not_le_of_gt hlt
    exact le_trans (by exact_mod_cast hlow) (hd x hx y hy hne)
  exact le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (bound I hI m hm S hS sep) :
      (S.card : ℝ) ≤ (m : ℝ)^Module.finrank ℚ F) (Nat.cast_nonneg _)) hle

/-- All archimedean places are counted with the local multiplicity. -/
theorem norm_eq (x : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) =
        ∏ w : InfinitePlace F, ‖w.embedding (algebraMap (𝓞 F) F x)‖ ^ w.mult := by
  simp only [InfinitePlace.norm_embedding_eq]
  rw [Ideal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm,
      ← Algebra.coe_norm_int, ← Int.cast_abs, Rat.cast_intCast, Int.abs_eq_natAbs,
      Int.cast_natCast]

/-- The balls may have independent centers in each archimedean completion. -/
theorem coset_box (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (S : Finset (𝓞 F)) (hS : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ I)
    (a : InfinitePlace F → ℂ) (R : InfinitePlace F → ℝ) (hR : ∀ w, 0 ≤ R w)
    (hb : ∀ x ∈ S, ∀ w : InfinitePlace F,
        ‖w.embedding (algebraMap (𝓞 F) F x) - a w‖ ≤ R w) :
    (S.card : ℝ) * (Ideal.absNorm I : ℝ) ≤
       max (Ideal.absNorm I : ℝ) (∏ w, (4 * R w) ^ w.mult) := by
  let D := ∏ w : InfinitePlace F, (2 * R w) ^ w.mult
  have hD : 0 ≤ D := prod_nonneg (fun w _ => pow_nonneg (by linarith [hR w]) _)
  have hprod : 2 ^ Module.finrank ℚ F * D = ∏ w, (4 * R w) ^ w.mult := by
    have he : (2 : ℝ)^Module.finrank ℚ F = ∏ w : InfinitePlace F, (2 : ℝ)^w.mult := by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    unfold D
    rw [he, ← prod_mul_distrib]
    exact prod_congr rfl fun w _ => by rw [← mul_pow, show 2*(2*R w) = 4*R w by ring]
  rw [← hprod]
  refine pairwise I hI S hS hD ?_
  intro x hx y hy _
  rw [norm_eq]
  refine prod_le_prod (fun w _ => pow_nonneg (norm_nonneg _) _) (fun w _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [map_sub, map_sub, ← sub_sub_sub_cancel_right _ _ (a w), two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb x hx w) (hb y hy w))

/-- Uniform bound for any coset, including its possible central point. -/
theorem coset_count (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) {R : ℝ} (hR : 0 ≤ R)
    (S : Finset (𝓞 F)) (hS : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ I)
    (hb : ∀ x ∈ S, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ R) :
    (S.card : ℝ) * (Ideal.absNorm I : ℝ) ≤
      max (Ideal.absNorm I : ℝ) ((4*R)^Module.finrank ℚ F) := by
  have h := coset_box I hI S hS (fun _ => 0) (fun _ => R) (fun _ => hR)
    (by intro x hx w; rw [sub_zero]; exact hb x hx w.embedding)
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at h
  exact h

/-- Equation (boxpack), without a discriminant constant. -/
theorem count (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) {R : ℝ} (hR : 0 ≤ R)
    (S : Finset (𝓞 F)) (hS : ∀ x ∈ S, x ∈ I)
    (hn : ∀ x ∈ S, x ≠ 0)
    (hb : ∀ x ∈ S, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ R) :
    (S.card : ℝ) * (Ideal.absNorm I : ℝ) ≤ (4*R)^Module.finrank ℚ F := by
  obtain h|⟨x,hx⟩ := S.eq_empty_or_nonempty
  · rw [h, card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hnI : (Ideal.absNorm I : ℝ) ≤ (4*R)^Module.finrank ℚ F := by
    refine le_trans (Nat.cast_le.mpr (lower I (hn x hx) (hS x hx))) ?_
    rw [norm_eq, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    exact prod_le_prod (fun w _ => pow_nonneg (norm_nonneg _) _) fun w _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((hb x hx w.embedding).trans (by linarith)) _
  exact (coset_count I hI hR S (fun _ hx _ hy => I.sub_mem (hS _ hx) (hS _ hy)) hb).trans
    (max_le hnI le_rfl)

/-- A uniform bound on all finite subsets is a bound on the set itself. -/
private theorem lift_finite {α : Type*} (s : Set α) {N B : ℝ} (hN : 0 < N)
    (h : ∀ t : Finset α, (↑t : Set α) ⊆ s → (t.card : ℝ) * N ≤ B) :
    s.Finite ∧ (s.ncard : ℝ) * N ≤ B := by
  have hf : s.Finite := by
    by_contra hinf
    obtain ⟨m,hm⟩ := exists_nat_gt (B / N)
    obtain ⟨t,ht,hc⟩ := Set.Infinite.exists_subset_card_eq hinf m
    have ht' := h t ht
    rw [hc] at ht'
    exact (not_le_of_gt ((div_lt_iff₀ hN).mp hm)) ht'
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card s hf]
  exact h hf.toFinset (by simp)

/-- The full set of algebraic integers in a translated ideal coset
and archimedean box is finite, with the same volume bound. -/
theorem coset_box_set (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (v : 𝓞 F ⧸ I)
    (a : InfinitePlace F → ℂ) (R : InfinitePlace F → ℝ) (hR : ∀ w, 0 ≤ R w) :
    let s := {x : 𝓞 F | Ideal.Quotient.mk I x = v ∧ ∀ w : InfinitePlace F,
        ‖w.embedding (algebraMap (𝓞 F) F x) - a w‖ ≤ R w}
    s.Finite ∧ (s.ncard : ℝ) * (Ideal.absNorm I : ℝ) ≤
      max (Ideal.absNorm I : ℝ) (∏ w, (4 * R w) ^ w.mult) := by
  intro s
  refine lift_finite s (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp hI))) ?_
  intro t ht
  exact coset_box I hI t (fun _ hx _ hy =>
    Ideal.Quotient.eq.mp ((ht hx).1.trans (ht hy).1.symm)) a R hR (fun _ hx => (ht hx).2)

/-- The full set in (boxpack), including the case of radius zero. -/
theorem boxpack (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) {R : ℝ} (hR : 0 ≤ R) :
    let s := {x : 𝓞 F | x ∈ I ∧ x ≠ 0 ∧
      ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ R}
    s.Finite ∧ (s.ncard : ℝ) * (Ideal.absNorm I : ℝ) ≤ (4*R)^Module.finrank ℚ F := by
  intro s
  refine lift_finite s (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp hI))) ?_
  intro t ht
  exact count I hI hR t (fun _ hx => (ht hx).1) (fun _ hx => (ht hx).2.1)
    (fun _ hx => (ht hx).2.2)

/-- Weighted form allowing a different test at each label. -/
theorem mass {X : Type*} (S : Finset X) (z : X → 𝓞 F) (hz : Function.Injective z)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) (a : X → ℝ)
    {C H K : ℝ} (hC : 0 ≤ C) (hH : 0 < H) (hK : 0 ≤ K)
    (hn : ∀ x ∈ S, z x ≠ 0) (hi : ∀ x ∈ S, z x ∈ I)
    (hb : ∀ x ∈ S, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (z x))‖ ≤ C*H)
    (ha : ∀ x ∈ S, |a x| ≤ K / H^Module.finrank ℚ F) :
    ∑ x ∈ S, |a x| ≤ ((4*C)^Module.finrank ℚ F * K) * (1 / (Ideal.absNorm I : ℝ)) := by
  have hN : 0 < (Ideal.absNorm I : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero fun he => hI (Ideal.absNorm_eq_zero_iff.mp he))
  have he := count I hI (mul_nonneg hC hH.le) (S.image z)
    (by intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact hi x hx)
    (by intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact hn x hx)
    (by intro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact hb x hx)
  rw [Finset.card_image_of_injective S hz, ← mul_assoc, mul_pow] at he
  refine (sum_le_card_nsmul S _ _ ha).trans ?_
  rw [nsmul_eq_mul, ← mul_div_assoc, mul_one_div, div_le_div_iff₀ (by positivity) hN]
  convert mul_le_mul_of_nonneg_right he hK using 1 <;> ring

/-- Simultaneous control of a family of tests by one coloring. The explicit
budget uses the ideal norms, the archimedean box, and the atom bound. -/
theorem simultaneous {P C X J : Type*} [Fintype P] [DecidableEq P]
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype X] [Fintype J]
    (i : J → C) (S : X → Finset P) (a : J → X → ℝ)
    (z : X → 𝓞 F) (hz : Function.Injective z)
    (I : P → Ideal (𝓞 F)) (hI : ∀ p, I p ≠ ⊥)
    (hi : ∀ x, ∀ p ∈ S x, z x ∈ I p)
    {K : ℕ} (hS : ∀ x, (S x).card ≤ K)
    {A H M : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hM : 0 ≤ M)
    (hn : ∀ x, z x ≠ 0)
    (hb : ∀ x, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (z x))‖ ≤ A*H)
    (ha : ∀ j x, |a j x| ≤ M / H^Module.finrank ℚ F)
    {ε : ℝ} (he : 0 < ε)
    (ht : (Fintype.card J : ℝ) * ((Fintype.card C : ℝ) ^ K *
      (((4*A)^Module.finrank ℚ F * M)^2 *
      ∑ p, 1 / (Ideal.absNorm (I p) : ℝ)^2)) < ε ^ 2) :
    ∃ c : P → C, ∀ j, |(∑ x, a j x * ColorVariance.multiplier (i j) (S x) c) -
                        ∑ x, a j x| < ε := by
  refine ColorVariance.simultaneous i S a hS he (lt_of_le_of_lt ?_ ht)
  rw [← nsmul_eq_mul, ← Finset.card_univ (α := J), ← Finset.sum_const]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  have bound' := mass (univ.filter fun x => p ∈ S x) z hz (I p) (hI p) (a j)
    hA hH hM (fun x _ => hn x) (fun x hx => hi x p (mem_filter.mp hx).2)
    (fun x _ => hb x) (fun x _ => ha j x)
  have sqbound := pow_le_pow_left₀ (sum_nonneg fun x _ => abs_nonneg (a j x)) bound' 2
  rw [mul_pow, div_pow, one_pow] at sqbound
  exact sqbound

section Residue

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Complex mass pushed forward along residue labels. -/
def residue (t : Finset (𝓞 F)) (f : 𝓞 F → G) (a : 𝓞 F → ℂ) (v : G) : ℂ :=
  ∑ x ∈ t with f x = v, a x

/-- An explicit second-moment estimate for the remaining product in the
multiplicative convolution argument. Distinct labels need not be
exhaustive or injective as residue classes. -/
theorem residue_energy (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (t : Finset (𝓞 F)) (f : 𝓞 F → G)
    (hf : ∀ x ∈ t, ∀ y ∈ t, f x = f y → x - y ∈ I)
    (a : 𝓞 F → ℂ) (ht : ∑ x ∈ t, ‖a x‖ ≤ 1)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hb : ∀ x ∈ t, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ R)
    (ha : ∀ x ∈ t, ‖a x‖ ≤ M) :
    (Ideal.absNorm I : ℝ) * ∑ v, ‖residue t f a v‖^2 ≤
      max (Ideal.absNorm I : ℝ) ((4*R)^Module.finrank ℚ F) * M := by
  let B := max (Ideal.absNorm I : ℝ) ((4*R)^Module.finrank ℚ F) * M
  have hB : 0 ≤ B := by unfold B; positivity
  have htotal : ∑ v, ‖residue t f a v‖ ≤ 1 := by
    refine le_trans (sum_le_sum (fun v _ =>
      norm_sum_le (t.filter fun x => f x = v) a)) ?_
    rw [Finset.sum_fiberwise t f (fun x => ‖a x‖)]
    exact ht
  have hpoint (v : G) : (Ideal.absNorm I : ℝ) * ‖residue t f a v‖ ≤ B := by
    let u := t.filter fun x => f x = v
    have hu : ∀ x ∈ u, x ∈ t := fun _ h => (mem_filter.mp h).1
    have hc := coset_count I hI hR u
      (fun x hx y hy => hf _ (hu _ hx) _ (hu _ hy)
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) (fun _ hx => hb _ (hu _ hx))
    have hh : ‖residue t f a v‖ ≤ (u.card : ℝ) * M := by
      refine (norm_sum_le u a).trans ?_
      simpa only [nsmul_eq_mul] using
        sum_le_card_nsmul u (fun x => ‖a x‖) M (fun x hx => ha x (hu x hx))
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Ideal.absNorm I))).trans ?_
    rw [← mul_assoc, mul_comm (Ideal.absNorm I : ℝ)]
    exact mul_le_mul_of_nonneg_right hc hM
  refine le_trans (b := B * ∑ v, ‖residue t f a v‖) ?_ (mul_le_of_le_one_right hB htotal)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hpoint v) (norm_nonneg _)

/-- Combining the coset count and finite Fourier estimate proves the
centered energy bound for one product of rectangle indicators. -/
theorem mixing [CommGroup G] (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (t : Finset (𝓞 F)) (f : 𝓞 F → G)
    (hf : ∀ x ∈ t, ∀ y ∈ t, f x = f y → x - y ∈ I)
    (a : 𝓞 F → ℂ) (ht : ∑ x ∈ t, ‖a x‖ ≤ 1)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hb : ∀ x ∈ t, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ R)
    (ha : ∀ x ∈ t, ‖a x‖ ≤ M)
    (b : G → ℂ) {δ : ℝ}
    (h : ∀ χ : UnitMixing.Mode G, χ ≠ 0 → ‖UnitMixing.coeff b χ‖ ≤ δ) :
    let c := UnitMixing.conv b (residue t f a)
    (Ideal.absNorm I : ℝ) * ∑ v, ‖c v - UnitMixing.avg c‖^2 ≤
      δ^2 * (max (Ideal.absNorm I : ℝ) ((4*R)^Module.finrank ℚ F) * M) := by
  intro c
  refine (mul_le_mul_of_nonneg_left
    (UnitMixing.convolution_variance b (residue t f a) h) (Nat.cast_nonneg (Ideal.absNorm I))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (residue_energy I hI t f hf a ht hR hM hb ha) (sq_nonneg _)

end Residue

section Prime

open IsDedekindDomain

/-- A tail bound for any family of distinct ideals. The convergence input
is supplied by `SingularProduct.ideal_series F (3/2) (by norm_num)`. -/
theorem norm_tail {P : Type*} [Fintype P] (I : P → Ideal (𝓞 F))
    (hi : Function.Injective I) {W : ℝ} (hW : 0 < W)
    (hn : ∀ p, W ≤ (Ideal.absNorm (I p) : ℝ))
    (hs : Summable (fun J : Ideal (𝓞 F) => 1 / (Ideal.absNorm J : ℝ) ^ (3/2 : ℝ))) :
    (∑ p, 1 / (Ideal.absNorm (I p) : ℝ)^2) ≤
      (∑' J : Ideal (𝓞 F), 1 / (Ideal.absNorm J : ℝ) ^ (3/2 : ℝ)) / Real.sqrt W := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hW), sum_mul]
  have hsum := hs.sum_le_tsum (univ.image I) (fun _ _ => by positivity)
  rw [Finset.sum_image hi.injOn] at hsum
  refine le_trans (sum_le_sum fun p _ => ?_) hsum
  let q := (Ideal.absNorm (I p) : ℝ)
  have hq : 0 < q := hW.trans_le (hn p)
  change 1 / q^2 * Real.sqrt W ≤ 1 / q ^ (3/2 : ℝ)
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (hn p)) (by positivity)) ?_
  change Real.sqrt q * q ^ (3/2 : ℝ) ≤ q^2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq, show (1/2 : ℝ) + 3/2 = 2 by norm_num,
    Real.rpow_two]

/-- The roughness threshold and box size control the number of selected
prime divisors of a nonzero point. The support need not be exhaustive. -/
theorem support_bound {P : Type*} (I : P → HeightOneSpectrum (𝓞 F))
    (hi : Function.Injective I) {W : ℝ} (hW : 1 < W)
    (hn : ∀ p, W ≤ (Ideal.absNorm (I p).asIdeal : ℝ))
    (S : Finset P) {x : 𝓞 F} (hx : x ≠ 0) (hs : ∀ p ∈ S, x ∈ (I p).asIdeal)
    {R : ℝ}
    (hb : ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F x)‖ ≤ R)
    {K : ℕ} (hK : R^Module.finrank ℚ F < W^(K+1)) :
    S.card ≤ K := by
  have hd : (∏ p ∈ S, (I p).asIdeal) ∣ Ideal.span {x} := by
    apply Finset.prod_dvd_of_coprime
    · intro p _ q _ h
      exact Ideal.isCoprime_of_isMaximal (fun e => h (hi (HeightOneSpectrum.ext e)))
    · intro p hp
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hs p hp
  have hp : 0 < Ideal.absNorm (Ideal.span {x}) := by
    rw [Nat.pos_iff_ne_zero, ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hx
  have h := Nat.le_of_dvd hp (map_dvd Ideal.absNorm hd)
  rw [map_prod] at h
  by_contra! hbad
  apply not_le_of_gt hK
  calc
    _ ≤ W^S.card := pow_le_pow_right₀ hW.le hbad
    _ = ∏ _p ∈ S, W := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ S, (Ideal.absNorm (I p).asIdeal : ℝ) :=
      Finset.prod_le_prod (fun _ _ => zero_le_one.trans hW.le) (fun p _ => hn p)
    _ ≤ (Ideal.absNorm (Ideal.span {x}) : ℝ) := by exact_mod_cast h
    _ ≤ _ := by
      rw [norm_eq, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
      exact prod_le_prod (fun w _ => pow_nonneg (norm_nonneg _) _) fun w _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hb w.embedding) _

/-- One coloring works for all tests at a finite scale. All arithmetic
bounds on the primes in the support follow from distinctness, divisibility
and the cutoff. The variance budget depends on the field through its ideal
series at 3/2. -/
theorem simultaneous_large {P C X J : Type*} [Fintype P] [DecidableEq P]
    [Fintype C] [DecidableEq C] [Nonempty C] [Fintype X] [Fintype J]
    (i : J → C) (S : X → Finset P) (a : J → X → ℝ)
    (z : X → 𝓞 F) (hz : Function.Injective z)
    (I : P → HeightOneSpectrum (𝓞 F)) (hinj : Function.Injective I)
    (hi : ∀ x, ∀ p ∈ S x, z x ∈ (I p).asIdeal)
    {W : ℝ} (hW : 1 < W) (hcut : ∀ p, W ≤ (Ideal.absNorm (I p).asIdeal : ℝ))
    {A H M : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hM : 0 ≤ M)
    (hn : ∀ x, z x ≠ 0)
    (hb : ∀ x, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (z x))‖ ≤ A*H)
    (ha : ∀ j x, |a j x| ≤ M / H^Module.finrank ℚ F)
    {K : ℕ} (hK : (A*H)^Module.finrank ℚ F < W^(K+1))
    (hs : Summable (fun L : Ideal (𝓞 F) => 1 / (Ideal.absNorm L : ℝ) ^ (3/2 : ℝ)))
    {ε : ℝ} (he : 0 < ε)
    (ht : (Fintype.card J : ℝ) * ((Fintype.card C : ℝ) ^ K *
      (((4*A)^Module.finrank ℚ F * M)^2 *
      ((∑' L : Ideal (𝓞 F), 1 / (Ideal.absNorm L : ℝ) ^ (3/2 : ℝ)) / Real.sqrt W))) < ε ^ 2) :
    ∃ c : P → C, ∀ j, |(∑ x, a j x * ColorVariance.multiplier (i j) (S x) c) -
                        ∑ x, a j x| < ε := by
  have hS := fun x => support_bound I hinj hW hcut (S x) (hn x) (hi x)
    (hb x) hK
  refine simultaneous i S a z hz (fun p => (I p).asIdeal) (fun p => (I p).ne_bot)
    hi hS hA hH hM hn hb ha he (lt_of_le_of_lt ?_ ht)
  have ht' := norm_tail (fun p => (I p).asIdeal)
    (fun _ _ e => hinj (HeightOneSpectrum.ext e)) (zero_lt_one.trans hW) hcut hs
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht' (sq_nonneg _)) (by positivity)) (by positivity)

end Prime

end IdealPacking
#print axioms IdealPacking.norm_tail
#print axioms IdealPacking.support_bound
#print axioms IdealPacking.simultaneous_large
#print axioms IdealPacking.mixing
#print axioms IdealPacking.residue_energy
#print axioms IdealPacking.simultaneous
#print axioms IdealPacking.coset_box_set
#print axioms IdealPacking.boxpack
#print axioms IdealPacking.coset_box
#print axioms IdealPacking.count

