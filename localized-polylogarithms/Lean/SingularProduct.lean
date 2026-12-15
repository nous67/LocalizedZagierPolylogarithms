import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# The singular Euler product of the three-term count

A squarefree conductor is indexed by its finite set of prime divisors.
The analytic arguments start with the displayed local corrections. They do not
assert the circle-method decomposition or the computation of the unit averages.
The necessary norm summability is proved from Mathlib's ideal-counting theorem.
-/

noncomputable section

namespace SingularProduct
open Filter Ideal NumberField Topology nonZeroDivisors Asymptotics

/-- Absolute convergence of the ideal series at every real exponent above one.
The zero ideal contributes zero by the convention for real division. -/
theorem ideal_series (K : Type*) [Field K] [NumberField K] (x : ℝ) (hx : 1 < x) :
    Summable (fun I : Ideal (𝓞 K) => 1 / (absNorm I : ℝ) ^ x) := by
  let a : ℕ → ℝ := fun n => Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  have hcount : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, a k) / (n : ℝ))
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, a, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => finite_setOf_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hs : LSeriesSummable (fun n => (a n : ℂ)) (x : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
      (fun _ => Nat.cast_nonneg _) zero_le_one hx
    exact isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hcount)
  let fiber := fun n : ℕ => {I : Ideal (𝓞 K) | absNorm I = n}
  refine (summable_partition (s := fiber) (fun I => by dsimp; positivity)
    (fun I => ⟨absNorm I, rfl, fun _ h => Eq.symm h⟩)).mpr ⟨?_, ?_⟩
  · intro n
    letI : Fintype (fiber n) := (finite_setOf_absNorm_eq n).fintype
    exact (hasSum_fintype _).summable
  · unfold LSeriesSummable at hs
    refine hs.norm.congr fun n => ?_
    rw [LSeries.norm_term_eq, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ a n from
      Nat.cast_nonneg _), Complex.ofReal_re]
    have heq : (fun I : fiber n => 1 / (absNorm I.val : ℝ) ^ x) =
        (fun _ : fiber n => 1 / (n : ℝ) ^ x) := by
      funext I
      rw [show absNorm I.val = n from I.property]
    rw [heq, tsum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    split_ifs with h
    · subst n
      simp [Real.zero_rpow (by linarith : x ≠ 0)]
    · rfl

variable {ι : Type*}

/-- Summing over squarefree supports. A finite family of supports lies inside
the powerset of its union, where the ordinary product expansion applies. -/
theorem summable_supports {f : ι → ℝ} (h : Summable f) (hn : ∀ i, 0 ≤ f i) :
    Summable (fun s : Finset ι => ∏ i ∈ s, f i) := by
  classical
  refine summable_of_sum_le (c := Real.exp (∑' i, f i))
    (fun s => Finset.prod_nonneg (fun i _ => hn i)) fun S => ?_
  let u := S.biUnion id
  have hsub : S ⊆ u.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (fun i hi => Finset.mem_biUnion.mpr ⟨s, hs, hi⟩)
  calc
    _ ≤ ∑ s ∈ u.powerset, ∏ i ∈ s, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Finset.prod_nonneg fun i _ => hn i)
    _ = ∏ i ∈ u, (1 + f i) := (Finset.prod_one_add u).symm
    _ ≤ ∏ i ∈ u, Real.exp (f i) := Finset.prod_le_prod
      (fun i _ => add_nonneg zero_le_one (hn i))
      (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (f i))
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (h.sum_le_tsum u (fun i _ => hn i))

variable (q : ι → ℕ) (bad : Finset ι)

/-- The correction to 1 at a prime, with `bad` the primes dividing ABC. -/
def correction (i : ι) : ℝ := by
  classical
  exact if i ∈ bad then ((q i : ℝ) - 1)⁻¹ else -(((q i : ℝ) - 1)^2)⁻¹

def coefficient (s : Finset ι) : ℝ := ∏ i ∈ s, correction q bad i

def conductorNorm (s : Finset ι) : ℝ := ∏ i ∈ s, (q i : ℝ)

/-- The half-moment of the absolute coefficients. -/
def moment : ℝ :=
  ∑' s : Finset ι, |coefficient q bad s| * Real.sqrt (conductorNorm q s)

variable {q bad}

theorem factor_pos (hq : ∀ i, 2 ≤ q i) (h₂ : ∀ i, q i = 2 → i ∈ bad) (i : ι) :
    0 < 1 + correction q bad i := by
  classical
  have hi : (2 : ℝ) ≤ q i := by exact_mod_cast hq i
  unfold correction
  split_ifs with h
  · exact add_pos one_pos (inv_pos.mpr (by linarith))
  · have hne : q i ≠ 2 := mt (h₂ i) h
    have ht : (2 : ℝ) < q i := by exact_mod_cast lt_of_le_of_ne (hq i) (Ne.symm hne)
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))

theorem weighted_correction_summable (bad : Finset ι) (hq : ∀ i, 2 ≤ q i)
    (hz : Summable (fun i => 1 / (q i : ℝ) ^ (3 / 2 : ℝ))) :
    Summable (fun i => |correction q bad i| * Real.sqrt (q i)) := by
  classical
  refine (hz.mul_left 4).of_norm_bounded_eventually ?_
  filter_upwards [bad.eventually_cofinite_notMem] with i hi
  have ht : (2 : ℝ) ≤ q i := by exact_mod_cast hq i
  have hp : (0 : ℝ) < q i := by linarith
  have hm : (0 : ℝ) < (q i : ℝ) - 1 := by linarith
  have heq : 1 / (q i : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (q i) / (q i : ℝ)^2 := by
    rw [one_div, ← Real.rpow_neg hp.le, Real.sqrt_eq_rpow,
      show -(3 / 2 : ℝ) = 1 / 2 - (2 : ℕ) by norm_num,
      Real.rpow_sub hp, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (by positivity), correction, if_neg hi, abs_neg, abs_of_pos
    (by positivity), heq, inv_mul_eq_div, ← mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left
    (show (q i : ℝ)^2 ≤ 4 * ((q i : ℝ) - 1)^2 by nlinarith) (Real.sqrt_nonneg (q i))]

theorem sqrt_conductor (q : ι → ℕ) (s : Finset ι) :
    Real.sqrt (conductorNorm q s) = ∏ i ∈ s, Real.sqrt (q i) := by
  have h : (∏ i ∈ s, Real.sqrt (q i)) ^ 2 = conductorNorm q s := by
    rw [← Finset.prod_pow]
    simp [conductorNorm]
  rw [← h, Real.sqrt_sq (Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _))]

/-- A summary of the local and global estimates. -/
structure Estimates (q : ι → ℕ) (bad : Finset ι) : Prop where
  local_abs : Summable fun i => |correction q bad i|
  local_log_abs : Summable fun i => |Real.log (1 + correction q bad i)|
  converges : Multipliable fun i => 1 + correction q bad i
  positive : 0 < ∏' i, (1 + correction q bad i)
  expansion : ∏' i, (1 + correction q bad i) = ∑' s, coefficient q bad s
  absolute : Summable fun s => |coefficient q bad s|
  weighted : Summable fun s => |coefficient q bad s| * Real.sqrt (conductorNorm q s)

theorem estimates (hq : ∀ i, 2 ≤ q i) (h₂ : ∀ i, q i = 2 → i ∈ bad)
    (hz : Summable (fun i => 1 / (q i : ℝ) ^ (3 / 2 : ℝ))) : Estimates q bad := by
  have hw := weighted_correction_summable bad hq hz
  have ha : Summable (fun i => |correction q bad i|) := by
    refine hw.of_nonneg_of_le (fun _ => abs_nonneg _) fun i => ?_
    apply le_mul_of_one_le_right (abs_nonneg _)
    apply Real.le_sqrt_of_sq_le
    have ht : (2 : ℝ) ≤ q i := by exact_mod_cast hq i
    linarith
  have hc : Summable (correction q bad) := summable_abs_iff.mp ha
  have hl := Real.summable_log_one_add_of_summable hc
  have hs : Summable (fun s => |coefficient q bad s|) := by
    simpa only [coefficient, Finset.abs_prod] using
      summable_supports ha (fun _ => abs_nonneg _)
  refine ⟨ha, hl.abs, Real.multipliable_one_add_of_summable hc, ?_,
    tprod_one_add (f := correction q bad) (summable_abs_iff.mp hs), hs, ?_⟩
  · rw [← Real.rexp_tsum_eq_tprod (factor_pos hq h₂) hl]
    exact Real.exp_pos _
  · simpa only [coefficient, Finset.abs_prod, sqrt_conductor, Finset.prod_mul_distrib]
      using summable_supports hw (fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-- Any family of omitted squarefree conductors, with no restriction other than
the common lower bound on their norms, costs at most the half-moment divided by
the square root of the cutoff. -/
theorem Estimates.tail (h : Estimates q bad) (T : Set (Finset ι))
    {B : ℝ} (hB : 0 < B) (hT : ∀ s ∈ T, B ≤ conductorNorm q s) :
    (∑' s : T, |coefficient q bad s.val|) ≤ moment q bad / Real.sqrt B := by
  have hp := Real.sqrt_pos_of_pos hB
  rw [le_div_iff₀ hp, ← tsum_mul_right]
  exact (Summable.tsum_le_tsum
    (fun s : T => mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hT s.val s.property)) (abs_nonneg (coefficient q bad s.val)))
    ((h.absolute.subtype T).mul_right _) (h.weighted.subtype T)).trans
    (h.weighted.tsum_subtype_le _ T (fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)))

/-- Direct error estimate for a finite sum of coefficients. -/
theorem Estimates.truncation (h : Estimates q bad) (S : Finset (Finset ι))
    {B : ℝ} (hB : 0 < B) (hS : ∀ s ∉ S, B ≤ conductorNorm q s) :
    |(∏' i, (1 + correction q bad i)) - ∑ s ∈ S, coefficient q bad s| ≤
      moment q bad / Real.sqrt B := by
  let T : Set (Finset ι) := (S : Set (Finset ι))ᶜ
  rw [h.expansion, ← h.absolute.of_abs.sum_add_tsum_subtype_compl S, add_sub_cancel_left]
  have ht : Summable (fun s : T => ‖coefficient q bad s.val‖) := by
    simp only [Real.norm_eq_abs]
    exact h.absolute.subtype T
  have hle := norm_tsum_le_tsum_norm ht
  simp only [Real.norm_eq_abs] at hle
  exact hle.trans (h.tail T hB hS)

theorem norm_le_conductor (hq : ∀ i, 2 ≤ q i) {s : Finset ι} {i : ι} (hi : i ∈ s) :
    (q i : ℝ) ≤ conductorNorm q s := by
  classical
  have h : (1 : ℝ) ≤ ∏ j ∈ s.erase i, (q j : ℝ) := by
    calc
      (1 : ℝ) = ∏ _ ∈ s.erase i, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
        (fun j _ => by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) (hq j))
  unfold conductorNorm
  rw [← Finset.mul_prod_erase _ _ hi]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) h

/-- Finite prime product truncation, allowing any extra primes in the cutoff. -/
theorem Estimates.prime_truncation (h : Estimates q bad) (hq : ∀ i, 2 ≤ q i)
    (u : Finset ι) {B : ℝ} (hB : 0 < B) (hu : ∀ i, (q i : ℝ) ≤ B → i ∈ u) :
    |(∏' i, (1 + correction q bad i)) - ∏ i ∈ u, (1 + correction q bad i)| ≤
      moment q bad / Real.sqrt B := by
  rw [Finset.prod_one_add]
  refine h.truncation u.powerset hB (fun s hs => ?_)
  by_contra! hlt
  exact hs (Finset.mem_powerset.mpr (fun i hi =>
    hu i ((norm_le_conductor hq hi).trans hlt.le)))

open IsDedekindDomain

variable (K : Type*) [Field K] [NumberField K]

/-- Norm of a nonzero prime ideal in the number field. -/
def primeNorm (p : HeightOneSpectrum (𝓞 K)) : ℕ := absNorm p.asIdeal

theorem primeNorm_ge_two (p : HeightOneSpectrum (𝓞 K)) : 2 ≤ primeNorm K p := by
  have hn : absNorm p.asIdeal ≠ 0 := mt absNorm_eq_zero_iff.mp p.ne_bot
  have ho : absNorm p.asIdeal ≠ 1 := mt absNorm_eq_one_iff.mp p.isPrime.ne_top
  unfold primeNorm
  omega

/-- The only local coverage hypothesis is that all norm-two primes divide ABC.
There is no input convergence hypothesis. -/
theorem numberField (bad : Finset (HeightOneSpectrum (𝓞 K)))
    (h₂ : ∀ p, primeNorm K p = 2 → p ∈ bad) : Estimates (primeNorm K) bad := by
  apply estimates (primeNorm_ge_two K) h₂
  exact (ideal_series K (3 / 2 : ℝ) (by norm_num)).comp_injective
    (i := fun p : HeightOneSpectrum (𝓞 K) => p.asIdeal)
    (fun _ _ h => HeightOneSpectrum.ext h)

/-- All prime ideals of norm at most B. -/
def primesUpTo (B : ℝ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  let h : {p : HeightOneSpectrum (𝓞 K) | primeNorm K p ≤ ⌊B⌋₊}.Finite :=
    (finite_setOf_absNorm_le (S := 𝓞 K) ⌊B⌋₊).preimage
      (f := fun p : HeightOneSpectrum (𝓞 K) => p.asIdeal)
      (fun _ _ _ _ h => HeightOneSpectrum.ext h)
  h.toFinset

theorem mem_primesUpTo {B : ℝ} (hB : 0 < B) (p : HeightOneSpectrum (𝓞 K)) :
    p ∈ primesUpTo K B ↔ (primeNorm K p : ℝ) ≤ B := by
  unfold primesUpTo
  rw [Set.Finite.mem_toFinset]
  exact Nat.le_floor_iff hB.le

/-- Squarefree conductors of norm at most B. -/
def conductorsUpTo (B : ℝ) : Finset (Finset (HeightOneSpectrum (𝓞 K))) :=
  (primesUpTo K B).powerset.filter (fun s => conductorNorm (primeNorm K) s ≤ B)

theorem mem_conductorsUpTo {B : ℝ} (hB : 0 < B) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    s ∈ conductorsUpTo K B ↔ conductorNorm (primeNorm K) s ≤ B := by
  rw [conductorsUpTo, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun hs => ⟨fun p hp =>
    (mem_primesUpTo K hB p).mpr ((norm_le_conductor (primeNorm_ge_two K) hp).trans hs), hs⟩⟩

theorem prime_error (bad : Finset (HeightOneSpectrum (𝓞 K)))
    (h₂ : ∀ p, primeNorm K p = 2 → p ∈ bad) {B : ℝ} (hB : 0 < B) :
    |(∏' p, (1 + correction (primeNorm K) bad p)) -
      ∏ p ∈ primesUpTo K B, (1 + correction (primeNorm K) bad p)| ≤
    moment (primeNorm K) bad / Real.sqrt B :=
  (numberField K bad h₂).prime_truncation (primeNorm_ge_two K) (primesUpTo K B) hB
    (fun p => (mem_primesUpTo K hB p).mpr)

theorem conductor_error (bad : Finset (HeightOneSpectrum (𝓞 K)))
    (h₂ : ∀ p, primeNorm K p = 2 → p ∈ bad) {B : ℝ} (hB : 0 < B) :
    |(∏' p, (1 + correction (primeNorm K) bad p)) -
      ∑ s ∈ conductorsUpTo K B, coefficient (primeNorm K) bad s| ≤
    moment (primeNorm K) bad / Real.sqrt B :=
  (numberField K bad h₂).truncation (conductorsUpTo K B) hB
    (fun s hs => le_of_not_ge (mt (mem_conductorsUpTo K hB s).mpr hs))

end SingularProduct

#print axioms SingularProduct.ideal_series
#print axioms SingularProduct.estimates
#print axioms SingularProduct.numberField
#print axioms SingularProduct.Estimates.tail
#print axioms SingularProduct.Estimates.truncation
#print axioms SingularProduct.prime_error
#print axioms SingularProduct.conductor_error
