import LocalEuler
import ScreenPrune

/-!
# The sieve at prime ideals coprime to a prescribed modulus

The unit condition excludes the omitted primes even at prime powers.
All statements use the original ring of integers and its finite quotients.
-/
noncomputable section
open NumberField IsDedekindDomain Finset Filter
open scoped Classical
namespace RoughPrime
open SingularProduct LocalEuler

variable (F : Type*) [Field F] [NumberField F]

abbrev Pr := HeightOneSpectrum (𝓞 F)

def eligible (W : ℝ) (q : Ideal (𝓞 F)) : Finset (Pr F) :=
  (primesUpTo F W).filter (fun p => ¬q ≤ p.asIdeal)

def rough (W : ℝ) (x : 𝓞 F) : Prop := ∀ p ∈ primesUpTo F W, x ∉ p.asIdeal

def sifted (W : ℝ) (X : Finset (𝓞 F)) := X.filter (rough F W)

def rate (p : Pr F) := 1 / (primeNorm F p : ℝ)

def model (W : ℝ) (q : Ideal (𝓞 F)) : ℝ :=
  1 / (Ideal.absNorm q : ℝ) * ∏ p ∈ eligible F W q, (1 - rate F p)

theorem rate_bounds (p : Pr F) : rate F p ∈ Set.Icc (0:ℝ) 1 := by
  have h : (2:ℝ) ≤ primeNorm F p := by exact_mod_cast primeNorm_ge_two F p
  exact ⟨by unfold rate; positivity, div_le_self zero_le_one (by linarith)⟩

theorem reciprocal {W : ℝ} (hw : 0 < W) (p : Pr F) (hp : p ∈ primesUpTo F W) :
    1 ≤ W * rate F p := by
  have h : (2:ℝ) ≤ primeNorm F p := by exact_mod_cast primeNorm_ge_two F p
  rw [rate, ← mul_div_assoc, mul_one, le_div_iff₀ (by linarith), one_mul]
  exact (mem_primesUpTo F hw p).mp hp

theorem unit_of_rough {W : ℝ} (hw : 0 < W) {q : Ideal (𝓞 F)}
    (hq : q ≠ ⊥) (hn : (Ideal.absNorm q : ℝ) ≤ W)
    {x : 𝓞 F} (hx : rough F W x) : IsUnit (Ideal.Quotient.mk q x) := by
  apply ScreenPrune.quotient_unit
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨hxm,hqm⟩ := sup_le_iff.mp hle
  let p : Pr F := ⟨m,hm.isPrime,fun e => hq (le_bot_iff.mp (e ▸ hqm))⟩
  have hpos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq)
  have hn' : primeNorm F p ≤ Ideal.absNorm q :=
    Nat.le_of_dvd hpos (Ideal.absNorm_dvd_absNorm_of_le hqm)
  exact hx p ((mem_primesUpTo F hw p).mpr
    (le_trans (by exact_mod_cast hn') hn)) ((Ideal.span_singleton_le_iff_mem _).mp hxm)

theorem rough_iff {W : ℝ} {q : Ideal (𝓞 F)} {x : 𝓞 F}
    (hx : IsUnit (Ideal.Quotient.mk q x)) :
    rough F W x ↔ ∀ p ∈ eligible F W q, x ∉ p.asIdeal := by
  refine ⟨fun h p hp => h p (mem_filter.mp hp).1, fun h p hp => ?_⟩
  by_cases he : q ≤ p.asIdeal
  · have hn : IsUnit (Ideal.Quotient.mk p.asIdeal x) :=
      hx.map (Ideal.Quotient.factor he)
    exact fun he' => hn.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr he')
  · exact h p (mem_filter.mpr ⟨hp,he⟩)

theorem sieve_eq (W : ℝ) (X : Finset (𝓞 F)) (q : Ideal (𝓞 F)) (v : 𝓞 F ⧸ q)
    (hv : IsUnit v) :
    (sifted F W X).filter (fun x => Ideal.Quotient.mk q x = v) =
    (X.filter (fun x => Ideal.Quotient.mk q x = v)).filter
      (fun x => ∀ p ∈ eligible F W q, x ∉ p.asIdeal) := by
  ext x
  simp only [sifted, mem_filter]
  by_cases he : Ideal.Quotient.mk q x = v
  · rw [rough_iff F (q := q) (x := x) (he.symm ▸ hv)]
    tauto
  · simp [he]

theorem coprime {W : ℝ} {q : Ideal (𝓞 F)} {D : Finset (Pr F)}
    (hD : D ⊆ eligible F W q) : IsCoprime q (modulus F D) := by
  apply IsCoprime.prod_right
  intro p hp
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h
  have he := (inferInstanceAs p.asIdeal.IsMaximal).eq_of_le h le_sup_right
  exact (mem_filter.mp (hD hp)).2 (he.symm ▸ (show q ≤ q ⊔ p.asIdeal from le_sup_left))

theorem mem_modulus (D : Finset (Pr F)) (x : 𝓞 F) :
    x ∈ modulus F D ↔ ∀ p ∈ D, x ∈ p.asIdeal := by
  rw [modulus_eq,Ideal.mem_iInf]
  exact ⟨fun h p hp => h ⟨p,hp⟩,fun h p => h _ p.property⟩

theorem norm_product (D : Finset (Pr F)) :
    (Ideal.absNorm (modulus F D) : ℝ) = ∏ p ∈ D, (primeNorm F p : ℝ) := by
  simp only [modulus, map_prod, Nat.cast_prod, primeNorm]

theorem rate_product (D : Finset (Pr F)) (a : ℝ) :
    1 / (a * (Ideal.absNorm (modulus F D) : ℝ)) =
      1/a * ∏ p ∈ D, rate F p := by
  simp only [norm_product, rate, one_div, prod_inv_distrib, mul_inv]

theorem norm_le {W : ℝ} (hw : 0 < W) {q : Ideal (𝓞 F)} {D : Finset (Pr F)}
    (hD : D ⊆ eligible F W q) :
    (Ideal.absNorm (modulus F D) : ℝ) ≤ W ^ D.card := by
  rw [norm_product, ← prod_const]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun p hp =>
    (mem_primesUpTo F hw p).mp (mem_filter.mp (hD hp)).1)

end RoughPrime
#print axioms RoughPrime.unit_of_rough
#print axioms RoughPrime.rough_iff
#print axioms RoughPrime.sieve_eq
#print axioms RoughPrime.coprime
#print axioms RoughPrime.mem_modulus
#print axioms RoughPrime.norm_le
