import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import SingularProduct
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Exact-conductor unit sums

Adapted from the project's WeightFive.ConductorSum. The last section links
the actual quotient-ring character sums to SingularProduct.

For a finite commutative ring the characters of exact conductor are the
primitive additive characters. A nonzero nilpotent forces cancellation
in one of two coprime unit averages. On a field the exact sum over the
nontrivial characters gives the increment of the Euler factor.
-/
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace LocalEuler
open SingularProduct

section FiniteRing
variable {R : Type*} [CommRing R] [Fintype R]

/-- Normalized average over unit residue classes. -/
def avg (ψ : AddChar R ℂ) (a : R) : ℂ :=
  (∑ x : R, if IsUnit x then ψ (a * x) else 0) /
  (∑ x : R, if IsUnit x then (1:ℂ) else 0)

/-- Sum of three normalized unit averages over exact-conductor characters. -/
def exactTerm (a b c : R) : ℂ :=
  ∑ ψ : AddChar R ℂ, if ψ.IsPrimitive then avg ψ a * avg ψ b * avg ψ c else 0

theorem avg_zero_of_nilpotent {ψ : AddChar R ℂ} (hp : ψ.IsPrimitive)
    {a z : R} (hz : IsNilpotent z) (ha : a * z ≠ 0) : avg ψ a = 0 := by
  obtain ⟨x,hx⟩ := AddChar.ne_one_iff.mp (hp ha)
  rw [AddChar.mulShift_apply, mul_assoc] at hx
  have hn : IsNilpotent (z * x) := by
    obtain ⟨k, hk⟩ := hz
    exact ⟨k, by rw [mul_pow, hk, zero_mul]⟩
  have hu (u : R) : IsUnit (u + z * x) ↔ IsUnit u := by
    refine ⟨fun h => ?_, fun h => hn.isUnit_add_left_of_commute h (.all _ _)⟩
    simpa only [add_neg_cancel_right] using
      hn.neg.isUnit_add_left_of_commute h (.all _ _)
  let f (u : R) : ℂ := if IsUnit u then ψ (a * u) else 0
  have h : (∑ u, f u) * ψ (a * (z * x)) = ∑ u, f u := by
    rw [Finset.sum_mul]
    refine (Fintype.sum_congr _ (fun u => f (u + z * x)) ?_).trans
      (Fintype.sum_bijective _ (AddGroup.addRight_bijective (z * x)) _ f (fun _ => rfl))
    intro u
    simp only [f, hu, mul_add, AddChar.map_add_eq_mul, ite_mul, zero_mul]
  rw [mul_comm] at h
  unfold avg
  change (∑ u, f u) / _ = 0
  rw [eq_zero_of_mul_eq_self_left hx h, zero_div]

theorem vanishing {a b : R} (c : R) (hab : IsCoprime a b)
    {z : R} (hz : IsNilpotent z) (hne : z ≠ 0) : exactTerm a b c = 0 := by
  apply Finset.sum_eq_zero
  intro ψ _
  split
  · rename_i hp
    by_cases ha : a * z = 0
    · have hb : b * z ≠ 0 := by
        intro h
        obtain ⟨x,y,hxy⟩ := hab
        apply hne
        calc z = (x * a + y * b) * z := by rw [hxy, one_mul]
             _ = 0 := by rw [add_mul, mul_assoc, mul_assoc, ha, h]; ring
      rw [avg_zero_of_nilpotent hp hz hb, mul_zero, zero_mul]
    · rw [avg_zero_of_nilpotent hp hz ha, zero_mul, zero_mul]
  · rfl

omit [Fintype R] in
/-- Vanishing at every nonzero prime power of exponent at least two. -/
theorem prime_power [IsDedekindDomain R] (I : Ideal R) (hI : I ≠ ⊥) (ht : I ≠ ⊤)
    {e : ℕ} (he : 2 ≤ e) [Fintype (R ⧸ I ^ e)]
    (a b c : R ⧸ I ^ e) (hab : IsCoprime a b) : exactTerm a b c = 0 := by
  obtain ⟨x, hx, hn⟩ := Set.exists_of_ssubset (show (↑(I ^ e) : Set R) ⊂ I from
    Ideal.pow_lt_self I hI ht e he)
  refine vanishing c hab (z := Ideal.Quotient.mk (I ^ e) x) ⟨e, ?_⟩ ?_
  · rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx e)
  · exact mt Ideal.Quotient.eq_zero_iff_mem.mp hn

end FiniteRing

section Field
variable {k : Type*} [Field k] [Fintype k]

theorem field_average {ψ : AddChar k ℂ} (h : ψ ≠ 1) (a : k) :
    avg ψ a = if a = 0 then 1 else -1 / ((Fintype.card k : ℂ) - 1) := by
  have hsum (f : k → ℂ) :
      (∑ x, if IsUnit x then f x else 0) = (∑ x, f x) - f 0 := by
    calc
      _ = ∑ x, (f x - if x = 0 then f x else 0) := by
        apply Fintype.sum_congr
        intro x
        by_cases hx : x = 0 <;> simp [isUnit_iff_ne_zero,hx]
      _ = _ := by rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq']
  have hq : (Fintype.card k : ℂ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (Fintype.one_lt_card (α := k)).ne')
  unfold avg
  rw [hsum, hsum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero,
    AddChar.map_zero_eq_one]
  rw [show (∑ x : k, ψ (a * x)) = if a = 0 then (Fintype.card k : ℂ) else 0 by
    simpa only [mul_comm a, apply_ite Nat.cast, Nat.cast_zero] using AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one h)]
  split <;> simp [hq]

def increment (q : ℕ) (bad : Prop) [Decidable bad] : ℝ :=
  if bad then 1 / ((q : ℝ) - 1) else -(1 / ((q : ℝ) - 1)^2)

theorem field_term (a b c : k) (hab : IsCoprime a b) (hac : IsCoprime a c)
    (hbc : IsCoprime b c) :
    exactTerm a b c = (increment (Fintype.card k) (a * b * c = 0) : ℂ) := by
  let f (x : k) := if x = 0 then (1:ℂ) else -1 / ((Fintype.card k : ℂ) - 1)
  have hl (ψ : AddChar k ℂ) : (if ψ.IsPrimitive then avg ψ a * avg ψ b * avg ψ c else 0) =
      if ψ ≠ 1 then f a * f b * f c else 0 := by
    by_cases h : ψ = 1
    · have hn : ¬ ψ.IsPrimitive := fun hp => by simpa [h] using hp one_ne_zero
      rw [if_neg hn, if_neg (not_not.mpr h)]
    · rw [if_pos (AddChar.IsPrimitive.of_ne_one h), if_pos h, field_average h,
        field_average h, field_average h]
  unfold exactTerm
  simp_rw [hl]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have card : (Finset.univ.filter (fun ψ : AddChar k ℂ => ψ ≠ 1)).card = Fintype.card k - 1 := by
    rw [← Fintype.card_subtype, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      AddChar.card_eq]
  have hq := Fintype.one_lt_card (α := k)
  have hq' : (Fintype.card k : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne')
  rw [card, Nat.cast_sub hq.le, Nat.cast_one]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0
  all_goals simp [ha, hb, hc, f, increment] at *
  all_goals field_simp

end Field
section Product
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, CommRing (R i)]

def join (ψ : ∀ i, AddChar (R i) ℂ) : AddChar (∀ i, R i) ℂ where
  toFun x := ∏ i, ψ i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem join_single (ψ : ∀ i, AddChar (R i) ℂ) (i : ι) (x : R i) :
    join ψ (Pi.single i x) = ψ i x := by
  change (∏ j, ψ j (Pi.single i x j)) = _
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, AddChar.map_zero_eq_one]
  · simp

omit [Fintype ι] in
private theorem single_mul (i : ι) (a : R i) (y : ∀ j, R j) :
    Pi.single i a * y = Pi.single i (a * y i) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne hj]

theorem primitive_join (ψ : ∀ i, AddChar (R i) ℂ) :
    (join ψ).IsPrimitive ↔ ∀ i, (ψ i).IsPrimitive := by
  refine ⟨fun hp i a ha => ?_, fun hp x hx => ?_⟩
  · have hn : (Pi.single i a : ∀ i, R i) ≠ 0 := fun h => ha (by
      simpa using congrFun h i)
    obtain ⟨y,hy⟩ := AddChar.ne_one_iff.mp (hp hn)
    exact AddChar.ne_one_iff.mpr ⟨y i, by
      simpa only [AddChar.mulShift_apply, single_mul, join_single] using hy⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp (hp i hi)
    exact AddChar.ne_one_iff.mpr ⟨Pi.single i a, by
      rw [AddChar.mulShift_apply, mul_comm, single_mul, join_single, mul_comm]
      exact ha⟩

variable [∀ i, Fintype (R i)]

theorem bijective_join :
    Function.Bijective (join (R := R)) := by
  apply (Fintype.bijective_iff_injective_and_card join).mpr
  constructor
  · intro ψ χ h
    funext i
    apply AddChar.ext
    intro x
    simpa only [join_single] using DFunLike.congr_fun h (Pi.single i x)
  · rw [AddChar.card_eq, Fintype.card_pi, Fintype.card_pi]
    simp only [AddChar.card_eq]

omit [DecidableEq ι] in
private theorem prod_if_zero (P : ι → Prop) [DecidablePred P] (f : ι → ℂ) :
    (∏ i, if P i then f i else 0) = if ∀ i, P i then ∏ i, f i else 0 := by
  split
  · rename_i h
    simp [h]
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem avg_join (ψ : ∀ i, AddChar (R i) ℂ) (a : ∀ i, R i) :
    avg (join ψ) a = ∏ i, avg (ψ i) (a i) := by
  unfold avg
  rw [Finset.prod_div_distrib, Fintype.prod_sum, Fintype.prod_sum]
  refine congrArg₂ (· / ·) ?_ ?_
  · apply Fintype.sum_congr
    intro x
    simp only [prod_if_zero, Pi.isUnit_iff, join, AddChar.coe_mk, Pi.mul_apply]
  · apply Fintype.sum_congr
    intro x
    simp only [prod_if_zero, Pi.isUnit_iff, Finset.prod_const_one]

theorem exactTerm_pi (a b c : ∀ i, R i) :
    exactTerm a b c = ∏ i, exactTerm (a i) (b i) (c i) := by
  unfold exactTerm
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_bijective _ bijective_join _ _ ?_
  intro ψ
  simp only [prod_if_zero, primitive_join, avg_join, Finset.prod_mul_distrib]

end Product
section Equivalence
variable {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)

private theorem primitive_precomp {ψ : AddChar S ℂ} (hp : ψ.IsPrimitive) :
    (ψ.compAddMonoidHom e.toAddMonoidHom).IsPrimitive := by
  intro a ha
  obtain ⟨y,hy⟩ := AddChar.ne_one_iff.mp (hp ((map_ne_zero_iff e e.injective).mpr ha))
  refine AddChar.ne_one_iff.mpr ⟨e.symm y, ?_⟩
  change ψ (e (a * e.symm y)) ≠ 1
  rw [map_mul, e.apply_symm_apply]
  exact hy

variable [Fintype R] [Fintype S]

theorem avg_precomp (ψ : AddChar S ℂ) (a : R) :
    avg (ψ.compAddMonoidHom e.toAddMonoidHom) a = avg ψ (e a) := by
  unfold avg
  refine congrArg₂ (· / ·) (Fintype.sum_equiv e.toEquiv _ _ ?_)
    (Fintype.sum_equiv e.toEquiv _ _ ?_)
  · intro x
    change (if IsUnit x then ψ (e (a*x)) else 0) =
      if IsUnit (e x) then ψ (e a * e x) else 0
    simp only [map_mul, isUnit_map_iff e]
  · intro x
    change (if IsUnit x then (1:ℂ) else 0) = if IsUnit (e x) then 1 else 0
    simp only [isUnit_map_iff e]

theorem exactTerm_equiv (a b c : R) :
    exactTerm a b c = exactTerm (e a) (e b) (e c) := by
  symm
  let d : AddChar S ℂ ≃ AddChar R ℂ :=
    ⟨fun ψ => ψ.compAddMonoidHom e.toAddMonoidHom,
     fun ψ => ψ.compAddMonoidHom e.symm.toAddMonoidHom,
     fun ψ => AddChar.ext _ _ (fun x => congrArg ψ (e.apply_symm_apply x)),
     fun ψ => AddChar.ext _ _ (fun x => congrArg ψ (e.symm_apply_apply x))⟩
  refine Fintype.sum_equiv d _ _ ?_
  intro ψ
  have h : (d ψ).IsPrimitive ↔ ψ.IsPrimitive := by
    refine ⟨fun ha => ?_, primitive_precomp e⟩
    rw [← d.symm_apply_apply ψ]
    exact primitive_precomp e.symm ha
  rw [h]
  simp only [show d ψ = ψ.compAddMonoidHom e.toAddMonoidHom from rfl, avg_precomp]

end Equivalence
section Ideals
variable (F : Type*) [Field F] [NumberField F]

/-- The sum over the primitive characters of the actual quotient ring. -/
def idealTerm (I : Ideal (𝓞 F)) (a b c : 𝓞 F) : ℂ :=
  if h : I ≠ ⊥ then
    letI : Finite (𝓞 F ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp
      (mt Ideal.absNorm_eq_zero_iff.mp h)
    letI := Fintype.ofFinite (𝓞 F ⧸ I)
    exactTerm (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) (Ideal.Quotient.mk I c)
  else 0

theorem idealTerm_eq (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) [e : Fintype (𝓞 F ⧸ I)]
    (a b c : 𝓞 F) : idealTerm F I a b c =
      exactTerm (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b) (Ideal.Quotient.mk I c) := by
  unfold idealTerm
  rw [dif_pos hI]
  have he : e = Fintype.ofFinite (𝓞 F ⧸ I) := Subsingleton.elim _ _
  rw [he]

/-- Every nonradical conductor contributes zero, without a decomposition into
primary factors. The nonzero nilpotent can occur in any factor. -/
theorem nonradical (I : Ideal (𝓞 F)) (hn : ¬ I.IsRadical) {a b : 𝓞 F} (c : 𝓞 F)
    (hab : IsCoprime a b) : idealTerm F I a b c = 0 := by
  unfold idealTerm
  split
  · rename_i hI
    letI : Finite (𝓞 F ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp
      (mt Ideal.absNorm_eq_zero_iff.mp hI)
    letI := Fintype.ofFinite (𝓞 F ⧸ I)
    rw [Ideal.isRadical_iff_quotient_reduced] at hn
    have hx : ∃ z : 𝓞 F ⧸ I, IsNilpotent z ∧ z ≠ 0 := by
      by_contra! h
      exact hn ⟨h⟩
    obtain ⟨z,hz,hnz⟩ := hx
    exact vanishing _ (hab.map (Ideal.Quotient.mk I)) hz hnz
  · rfl

def enumeration (p : HeightOneSpectrum (𝓞 F)) : Fintype (𝓞 F ⧸ p.asIdeal) := by
  have h : 2 ≤ Nat.card (𝓞 F ⧸ p.asIdeal) := primeNorm_ge_two F p
  haveI : Finite (𝓞 F ⧸ p.asIdeal) := Nat.finite_of_card_ne_zero (by omega)
  exact Fintype.ofFinite _

/-- Squarefree conductor associated to a finite set of prime ideals. -/
def modulus (s : Finset (HeightOneSpectrum (𝓞 F))) : Ideal (𝓞 F) :=
  ∏ p ∈ s, p.asIdeal

omit [NumberField F] in
theorem modulus_ne_bot (s : Finset (HeightOneSpectrum (𝓞 F))) : modulus F s ≠ ⊥ :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => p.ne_bot)

theorem modulus_eq (s : Finset (HeightOneSpectrum (𝓞 F))) :
    modulus F s = ⨅ p : s, p.val.asIdeal := by
  have h := inf_prime_pow_eq_prod s (fun p => p.asIdeal) (fun _ => 1)
    (fun p _ => p.prime) (fun _ _ _ _ h => mt HeightOneSpectrum.ext h)
  simpa only [pow_one, Finset.inf_eq_iInf, modulus, iInf_subtype] using h.symm

/-- CRT with one genuine residue field at each prime of a squarefree conductor. -/
def splitRing (s : Finset (HeightOneSpectrum (𝓞 F))) :
    (𝓞 F ⧸ modulus F s) ≃+* ((p : s) → 𝓞 F ⧸ p.val.asIdeal) :=
  (Ideal.quotEquivOfEq (modulus_eq F s)).trans <|
    Ideal.quotientInfRingEquivPiQuotient _ (fun i j hij =>
      Ideal.isCoprime_iff_sup_eq.mpr <| Ideal.IsMaximal.coprime_of_ne
        (inferInstanceAs i.val.asIdeal.IsMaximal) (inferInstanceAs j.val.asIdeal.IsMaximal)
        (fun h => hij (Subtype.ext (HeightOneSpectrum.ext h))))

theorem idealTerm_prod (s : Finset (HeightOneSpectrum (𝓞 F))) (a b c : 𝓞 F) :
    idealTerm F (modulus F s) a b c = ∏ p ∈ s, idealTerm F p.asIdeal a b c := by
  letI : ∀ p : s, Fintype (𝓞 F ⧸ p.val.asIdeal) := fun p => enumeration F p
  let e := splitRing F s
  letI := Fintype.ofEquiv _ e.toEquiv.symm
  rw [idealTerm_eq _ _ (modulus_ne_bot F s), exactTerm_equiv e, exactTerm_pi,
    ← Finset.prod_coe_sort s (fun p => idealTerm F p.asIdeal a b c)]
  apply Finset.prod_congr rfl
  intro p _
  exact (idealTerm_eq F _ p.val.ne_bot a b c).symm

variable (S : Finset (HeightOneSpectrum (𝓞 F))) {a b c : 𝓞 F} (hab : IsCoprime a b)
  (hac : IsCoprime a c) (hbc : IsCoprime b c)
  (supp : ∀ p : HeightOneSpectrum (𝓞 F), p ∈ S ↔ a * b * c ∈ p.asIdeal)

include hab hac hbc supp

theorem at_prime (p : HeightOneSpectrum (𝓞 F)) :
    idealTerm F p.asIdeal a b c = (correction (primeNorm F) S p : ℂ) := by
  letI : Field (𝓞 F ⧸ p.asIdeal) := Ideal.Quotient.field _
  letI : Fintype (𝓞 F ⧸ p.asIdeal) := enumeration F p
  let f := Ideal.Quotient.mk p.asIdeal
  have hc : Fintype.card (𝓞 F ⧸ p.asIdeal) = primeNorm F p :=
    (Nat.card_eq_fintype_card).symm
  have he : f a * f b * f c = 0 ↔ p ∈ S := by
    rw [← map_mul, ← map_mul, supp]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [idealTerm_eq _ _ p.ne_bot, field_term _ _ _ (hab.map f) (hac.map f) (hbc.map f)]
  simp only [increment, he, hc, correction, one_div]

theorem squarefree (s : Finset (HeightOneSpectrum (𝓞 F))) :
    idealTerm F (modulus F s) a b c = (coefficient (primeNorm F) S s : ℂ) := by
  rw [idealTerm_prod, coefficient, Complex.ofReal_prod]
  exact Finset.prod_congr rfl (fun p _ => at_prime F S hab hac hbc supp p)


omit hab hac hbc supp
theorem modulus_injective : Function.Injective (modulus F) := by
  have criterion (p : HeightOneSpectrum (𝓞 F)) (U : Finset (HeightOneSpectrum (𝓞 F))) :
      p.asIdeal ∣ modulus F U ↔ p ∈ U := by
    rw [modulus, p.prime.dvd_finset_prod_iff]
    constructor
    · rintro ⟨q,hq,h⟩
      have he : q = p :=
        HeightOneSpectrum.ext ((inferInstanceAs q.asIdeal.IsMaximal).eq_of_le (Ideal.IsPrime.ne_top' (I := p.asIdeal))
          (Ideal.dvd_iff_le.mp h))
      exact he ▸ hq
    · exact fun hp => ⟨p,hp,dvd_refl _⟩
  intro U V h
  ext p
  rw [← criterion, ← criterion, h]

/-- Every nonzero radical ideal lies in the image of the squarefree map. -/
theorem radical_in_range (I : Ideal (𝓞 F)) (hne : I ≠ ⊥) (hr : I.IsRadical) :
    I ∈ Set.range (modulus F) := by
  let s := (Ideal.finite_factors (I := I) hne).toFinset
  have hs (p : HeightOneSpectrum (𝓞 F)) : p ∈ s ↔ I ≤ p.asIdeal := by
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_iff_le]
  refine ⟨s, ?_⟩
  rw [modulus_eq]
  apply le_antisymm
  · conv_rhs => rw [← hr.radical, Ideal.radical_eq_sInf]
    apply le_sInf
    intro J hJ
    have hn : J ≠ ⊥ := fun h => hne (le_bot_iff.mp (h ▸ hJ.1))
    let p : HeightOneSpectrum (𝓞 F) := ⟨J, hJ.2, hn⟩
    exact iInf_le _ (⟨p, (hs p).mpr hJ.1⟩ : s)
  · exact le_iInf (fun p => (hs p.val).mp p.property)

include hab in
theorem outside_squarefree (I : Ideal (𝓞 F)) (h : I ∉ Set.range (modulus F)) :
    idealTerm F I a b c = 0 := by
  by_cases hI : I = ⊥
  · simp [idealTerm, hI]
  · exact nonradical F I (fun hr => h (radical_in_range F I hI hr)) c hab

include hab hac hbc supp
variable (h₂ : ∀ p, primeNorm F p = 2 → p ∈ S)
include h₂

/-- The actual exact-conductor averages, summed over all integral ideals,
have the stated positive real Euler product as their sum. -/
theorem ideal_hasSum :
    HasSum (fun I => idealTerm F I a b c)
      ((∏' p, (1 + correction (primeNorm F) S p) : ℝ) : ℂ) := by
  have h := numberField F S h₂
  rw [h.expansion]
  apply ((modulus_injective F).hasSum_iff
    (fun I hI => outside_squarefree F (a := a) (b := b) (c := c) hab I hI)).mp
  simp only [Function.comp_def, squarefree F S hab hac hbc supp]
  exact Complex.hasSum_ofReal.mpr h.absolute.of_abs.hasSum

/-- The same identification transports the absolute half-moment to actual ideals. -/
theorem ideal_weighted :
    Summable (fun I => ‖idealTerm F I a b c‖ * Real.sqrt (Ideal.absNorm I)) := by
  refine ((modulus_injective F).summable_iff (fun I hI => ?_)).mp ?_
  · rw [outside_squarefree F hab I hI, norm_zero, zero_mul]
  · simp only [Function.comp_def, squarefree F S hab hac hbc supp]
    simpa only [Complex.norm_real, Real.norm_eq_abs, modulus, map_prod, Nat.cast_prod,
      primeNorm, conductorNorm] using (numberField F S h₂).weighted

theorem cutoff_error {T : ℝ} (hT : 0 < T) :
    ‖((∏' p, (1 + correction (primeNorm F) S p) : ℝ) : ℂ) -
      ∑ s ∈ conductorsUpTo F T, idealTerm F (modulus F s) a b c‖ ≤
      moment (primeNorm F) S / Real.sqrt T := by
  simp_rw [squarefree F S hab hac hbc supp]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact conductor_error F S h₂ hT

end Ideals

section Coefficients
variable (F : Type*) [Field F] [NumberField F] {a b c : 𝓞 F}

/-- The exceptional primes are determined by the three nonzero coefficients. -/
def exceptional (h : a * b * c ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {a * b * c}) (by
    exact mt Ideal.span_singleton_eq_bot.mp h)).toFinset

theorem mem_exceptional (h : a * b * c ≠ 0) (p : HeightOneSpectrum (𝓞 F)) :
    p ∈ exceptional F h ↔ a * b * c ∈ p.asIdeal := by
  simp only [exceptional, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_iff_le,
    Ideal.span_singleton_le_iff_mem]

/-- A version requiring only coefficient hypotheses, with no given support.
Zero ideal terms are set to zero. -/
theorem singular_series (h : a * b * c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h₂ : ∀ p, primeNorm F p = 2 → a * b * c ∈ p.asIdeal) :
    let S := exceptional F h
    let P := ∏' p, (1 + correction (primeNorm F) S p)
    0 < P ∧
    HasSum (fun I => idealTerm F I a b c) (P : ℂ) ∧
    Summable (fun I => ‖idealTerm F I a b c‖) ∧
    Summable (fun I => ‖idealTerm F I a b c‖ * Real.sqrt (Ideal.absNorm I)) := by
  let S := exceptional F h
  have hs : ∀ p, primeNorm F p = 2 → p ∈ S := fun p hp =>
    (mem_exceptional F h p).mpr (h₂ p hp)
  have hu := ideal_hasSum F S hab hac hbc (mem_exceptional F h) hs
  exact ⟨(numberField F S hs).positive, hu, hu.summable.norm,
    ideal_weighted F S hab hac hbc (mem_exceptional F h) hs⟩


/-- This form of the error bound permits arbitrary additional conductors
besides the ones at or below the prescribed norm threshold. -/
theorem ideal_error (h : a * b * c ≠ 0)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (h₂ : ∀ p, primeNorm F p = 2 → a * b * c ∈ p.asIdeal)
    (u : Finset (Ideal (𝓞 F))) {B : ℝ} (hB : 0 < B)
    (hu : ∀ I ∉ u, B ≤ (Ideal.absNorm I : ℝ)) :
    ‖((∏' p, (1 + correction (primeNorm F) (exceptional F h) p) : ℝ) : ℂ) -
      ∑ I ∈ u, idealTerm F I a b c‖ ≤
      (∑' I, ‖idealTerm F I a b c‖ * Real.sqrt (Ideal.absNorm I)) / Real.sqrt B := by
  obtain ⟨_, he, ha, hw⟩ := singular_series F h hab hac hbc h₂
  let T : Set (Ideal (𝓞 F)) := (u : Set (Ideal (𝓞 F)))ᶜ
  rw [← he.tsum_eq, ← he.summable.sum_add_tsum_subtype_compl u, add_sub_cancel_left]
  have ht : Summable (fun I : T => ‖idealTerm F I.val a b c‖) := ha.subtype T
  apply (norm_tsum_le_tsum_norm ht).trans
  rw [le_div_iff₀ (Real.sqrt_pos_of_pos hB), ← tsum_mul_right]
  exact (Summable.tsum_le_tsum
    (fun I : T => mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hu I.val I.property)) (norm_nonneg (idealTerm F I.val a b c)))
    (ht.mul_right _) (hw.subtype T)).trans
    (hw.tsum_subtype_le _ T (fun _ => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))

/-- Vanishing at powers of a nonzero prime on the ideal-indexed definition. -/
theorem ideal_prime_power (p : HeightOneSpectrum (𝓞 F)) {e : ℕ} (he : 2 ≤ e)
    (hab : IsCoprime a b) : idealTerm F (p.asIdeal ^ e) a b c = 0 := by
  have hI : p.asIdeal ^ e ≠ ⊥ := pow_ne_zero _ p.ne_bot
  letI : Finite (𝓞 F ⧸ p.asIdeal ^ e) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hI)
  letI := Fintype.ofFinite (𝓞 F ⧸ p.asIdeal ^ e)
  rw [idealTerm_eq _ _ hI]
  exact prime_power _ p.ne_bot p.isPrime.ne_top he _ _ _ (hab.map (Ideal.Quotient.mk _))

end Coefficients
end LocalEuler

#print axioms LocalEuler.prime_power
#print axioms LocalEuler.field_term
#print axioms LocalEuler.squarefree
#print axioms LocalEuler.ideal_hasSum
#print axioms LocalEuler.ideal_weighted
#print axioms LocalEuler.cutoff_error
#print axioms LocalEuler.singular_series
#print axioms LocalEuler.ideal_error
#print axioms LocalEuler.ideal_prime_power
