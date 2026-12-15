import IdealPacking
import SingularProduct

/-!
# Simultaneous probability laws on rough subsets of number-field tiles

There is no prescribed list of primes to color. The finite union of
prime divisors is extracted from the rough alphabet. Tests comprise
one total and all residue fibers at every color and tile. The model
for an uncolored class can depend on tile and modulus but must be
independent of the residue. Its value is eliminated by averaging.
-/
noncomputable section
namespace TileLaws
open Finset NumberField IsDedekindDomain

section Normalize
variable {X G : Type*} [Fintype G] [DecidableEq G]

/-- Eliminate the common main term by averaging over unit classes. -/
theorem centered [Nonempty G] (s : Finset X) (r : X → G)
    {N δ model : ℝ}
    (h : ∀ v : G, |((s.filter fun x => r x = v).card : ℝ) / N - model| ≤ δ)
    (v : G) :
    |((s.filter fun x => r x = v).card : ℝ) / N -
      ((s.card : ℝ) / N) / Fintype.card G| ≤ 2*δ := by
  let f : G → ℝ := fun y => ((s.filter fun x => r x = y).card : ℝ) / N
  have hf : ∑ y, f y = (s.card : ℝ) / N := by
    unfold f
    rw [← sum_div]
    have ht := sum_fiberwise s r (fun _ => (1:ℝ))
    simpa only [sum_const, nsmul_eq_mul, mul_one] using congrArg (fun z : ℝ => z / N) ht
  have hg : 0 < (Fintype.card G : ℝ) := by positivity
  have h₁ : |(s.card : ℝ) / N - (Fintype.card G : ℝ) * model| ≤ Fintype.card G * δ := by
    rw [← hf, ← show ∑ _ : G, model = Fintype.card G * model by simp, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun y _ => h y)).trans (by simp))
  have h₂ : |model - ((s.card : ℝ) / N) / Fintype.card G| ≤ δ := by
    rw [abs_sub_comm, div_sub' hg.ne', abs_div, abs_of_pos hg, div_le_iff₀ hg, mul_comm δ]
    exact h₁
  exact (abs_sub_le _ model _).trans ((add_le_add (h v) h₂).trans (by linarith))

theorem total_lower {N₀ T L δ : ℝ} (hL : 0 < L) (hd : δ ≤ 1 / (4*L))
    (h : 1/L - δ ≤ N₀) (hT : |T - N₀| ≤ δ) : 1/(2*L) ≤ T := by
  have h₂ : 1/(2*L) = 1/L - 2 * (1/(4*L)) := by field_simp; ring
  linarith only [h₂, h, (abs_le.mp hT).1, hd]

/-- The normalized error has no dependence on the number of classes. -/
theorem ratio {N₀ T V P L δ g : ℝ} (hL : 0 < L) (hd : δ ≤ 1 / (4*L))
    (h : 1/L - δ ≤ N₀) (hT : |T - N₀| ≤ δ) (hg : 1 ≤ g)
    (hV : |V - N₀/g| ≤ 2*δ) (hP : |P - V| ≤ δ) :
    |P/T - 1/g| ≤ 8*L*δ := by
  have hδ := (abs_nonneg _).trans hT
  have hg' : 0 < g := zero_lt_one.trans_le hg
  have hl := total_lower hL hd h hT
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hl
  have h₁ : |N₀ / g - T / g| ≤ δ := by
    rw [← sub_div, abs_div, abs_sub_comm, abs_of_pos hg']
    exact (div_le_self (abs_nonneg _) hg).trans hT
  have h₂ : |P - T / g| ≤ 4 * δ := by
    refine (abs_sub_le P V _).trans ?_
    exact (add_le_add hP ((abs_sub_le _ (N₀/g) _).trans (add_le_add hV h₁))).trans
      (by linarith)
  rw [show P/T - 1/g = (P-T/g)/T by field_simp, abs_div, abs_of_pos ht]
  refine (div_le_div₀ (by positivity) h₂ (by positivity) hl).trans ?_
  apply le_of_eq
  field_simp
  ring

variable [DecidableEq X]

def law (s : Finset X) (N : ℝ) (R : X → ℝ) (x : X) :=
  if x ∈ s then (R x / N) / ((∑ y ∈ s, R y) / N) else 0

theorem law_sum (s : Finset X) (N : ℝ) (R : X → ℝ)
    (t : Finset X) (ht : t ⊆ s) :
    ∑ x ∈ t, law s N R x = ((∑ x ∈ t, R x) / N) / ((∑ x ∈ s, R x) / N) := by
  rw [sum_div t, sum_div t]
  exact sum_congr rfl fun x hx => if_pos (ht hx)

theorem law_atom (s : Finset X) {N L D : ℝ} (R : X → ℝ) (hN : 0 < N) (hL : 0 < L)
    (hD : 0 ≤ D) (hR : ∀ x, 0 ≤ R x ∧ R x ≤ D)
    (ht : 1/(2*L) ≤ (∑ y ∈ s, R y) / N) (x : X) :
    0 ≤ law s N R x ∧ law s N R x ≤ 2*L*D/N := by
  unfold law
  split
  · have hp : 0 < (∑ y ∈ s, R y) / N := lt_of_lt_of_le (by positivity) ht
    refine ⟨div_nonneg (div_nonneg (hR x).1 hN.le) hp.le, ?_⟩
    refine (div_le_div₀ (by positivity) (div_le_div_of_nonneg_right (hR x).2 hN.le)
      (by positivity) ht).trans ?_
    exact le_of_eq (by field_simp)
  · exact ⟨le_rfl, by positivity⟩

omit [DecidableEq X] in
theorem support_lower (s : Finset X) (w : X → ℝ)
    {g ε D : ℝ} (hw : ∀ x, 0 ≤ w x ∧ w x ≤ D)
    (hs : |(∑ x ∈ s, w x) - 1/g| ≤ ε) :
    1/g - ε ≤ ((s.filter fun x => 0 < w x).card : ℝ) * D := by
  have h : 1/g - ε ≤ ∑ x ∈ s, w x := by linarith only [(abs_le.mp hs).1]
  rw [← sum_filter_of_ne (p := fun x => 0 < w x)
    (fun x _ hx => lt_of_le_of_ne (hw x).1 (Ne.symm hx))] at h
  refine h.trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul (s.filter fun x => 0 < w x)
    w D (fun x _ => (hw x).2)

end Normalize

section Arithmetic
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem coprime {x y : 𝓞 F} (hx : x ≠ 0)
    (hp : ∀ p : HeightOneSpectrum (𝓞 F), x ∈ p.asIdeal → y ∈ p.asIdeal → False) :
    IsCoprime x y := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra h
  obtain ⟨M,hM,hxy⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨h1,h2⟩ := sup_le_iff.mp hxy
  rw [Ideal.span_singleton_le_iff_mem] at h1 h2
  have hm : M ≠ ⊥ := fun h' => hx (by simpa [h'] using h1)
  exact hp ⟨M,hM.isPrime,hm⟩ h1 h2

def idealSum (F : Type) [Field F] [NumberField F] : ℝ :=
  ∑' I : Ideal (𝓞 F), 1 / (Ideal.absNorm I : ℝ) ^ (3/2 : ℝ)

/-- Simultaneous discrepancy for arbitrary finite sets of candidates.
N gives the desired normalization, independently of the box radius. -/
theorem colored {X C J : Type*} [Fintype X] [Fintype J]
    [Fintype C] [DecidableEq C] [Nonempty C]
    (z : X → 𝓞 F) (hz : Function.Injective z) (i : J → C) (test : J → Finset X)
    {W A H N δ : ℝ} {K : ℕ} (hW : 1 < W) (hA : 0 ≤ A) (hH : 0 < H)
    (hN : 0 < N) (hδ : 0 < δ)
    (hn : ∀ x, z x ≠ 0)
    (hcut : ∀ x (p : HeightOneSpectrum (𝓞 F)), z x ∈ p.asIdeal → W ≤ (Ideal.absNorm p.asIdeal : ℝ))
    (hb : ∀ x, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (z x))‖ ≤ A*H)
    (hK : (A*H)^Module.finrank ℚ F < W^(K+1))
    (ht : (Fintype.card J : ℝ) * ((Fintype.card C : ℝ)^K *
        (((4*A)^Module.finrank ℚ F)^2 * (idealSum F / Real.sqrt W))) <
      (δ*N/H^Module.finrank ℚ F)^2) :
    ∃ c : HeightOneSpectrum (𝓞 F) → C, ∃ R : C → X → ℝ,
      (∀ j x, 0 ≤ R j x ∧ R j x ≤ (Fintype.card C : ℝ)^K) ∧
      (∀ j x, R j x ≠ 0 → ∀ p : HeightOneSpectrum (𝓞 F), z x ∈ p.asIdeal → c p = j) ∧
      ∀ j, |(∑ x ∈ test j, R (i j) x) / N - ((test j).card : ℝ) / N| ≤ δ := by
  classical
  let primes := HeightOneSpectrum (𝓞 F)
  let ff : X → Finset primes := fun x =>
    (Ideal.finite_factors (I := Ideal.span {z x}) (by
      exact mt Ideal.span_singleton_eq_bot.mp (hn x))).toFinset
  have mem (p : primes) (x : X) : p ∈ ff x ↔ z x ∈ p.asIdeal := by
    simp only [ff,Set.Finite.mem_toFinset, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    rfl
  let D := univ.biUnion ff
  have memD (p : primes) : p ∈ D ↔ ∃ x, z x ∈ p.asIdeal := by
    simp only [D, mem_biUnion, mem_univ, true_and, mem]
  let P := ↥D
  let I : P → HeightOneSpectrum (𝓞 F) := Subtype.val
  have hinj : Function.Injective I := Subtype.val_injective
  let S : X → Finset P := fun x => univ.filter (fun p => z x ∈ (I p).asIdeal)
  have hi (x : X) (p : P) (hp : p ∈ S x) : z x ∈ (I p).asIdeal := (mem_filter.mp hp).2
  have hw (p : P) : W ≤ (Ideal.absNorm (I p).asIdeal : ℝ) := by
    obtain ⟨x,hx⟩ := (memD p.val).mp p.property
    exact hcut x _ hx
  let d := Module.finrank ℚ F
  let a : J → X → ℝ := fun j x => if x ∈ test j then 1 / H^d else 0
  have ha (j : J) (x : X) : |a j x| ≤ 1 / H^d := by
    unfold a
    split_ifs
    · exact le_of_eq (abs_of_pos (by positivity))
    · rw [abs_zero]; positivity
  obtain ⟨c,hc⟩ := IdealPacking.simultaneous_large i S a z hz I hinj hi hW hw hA hH
    zero_le_one hn hb ha hK (SingularProduct.ideal_series F (3/2) (by norm_num))
    (ε := δ*N/H^d) (by positivity) (by simpa only [mul_one] using ht)
  let R : C → X → ℝ := fun j x => ColorVariance.multiplier j (S x) c
  let color : primes → C := fun p => if hp : p ∈ D then c ⟨p,hp⟩ else Classical.arbitrary C
  refine ⟨color, R, ?_, ?_, ?_⟩
  · intro j x
    unfold R
    rw [ColorVariance.multiplier_eq]
    split
    · have hm : 1 ≤ (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
      exact ⟨by positivity, pow_le_pow_right₀ hm
        (IdealPacking.support_bound I hinj hW hw _ (hn x) (hi x) (hb x) hK)⟩
    · exact ⟨le_rfl, by positivity⟩
  · intro j x h p hp
    unfold R at h
    rw [ColorVariance.multiplier_eq] at h
    have hj := of_not_not (mt (fun he => if_neg he) h)
    have hd := (memD p).mpr ⟨x,hp⟩
    unfold color
    rw [dif_pos hd]
    exact hj ⟨p,hd⟩ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  · intro j
    have h₁ : ∑ x, a j x * ColorVariance.multiplier (i j) (S x) c =
        (∑ x ∈ test j, R (i j) x) / H^d := by
      simp only [a,R,ite_mul, zero_mul, one_div, inv_mul_eq_div, ← sum_filter,filter_mem_eq_inter,
        univ_inter, sum_div]
    have h₂ : ∑ x, a j x = ((test j).card : ℝ) / H^d := by
      simp only [a, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        mul_one_div]
    have h := (hc j).le
    rw [h₁,h₂, ← sub_div, abs_div,abs_of_pos (show 0 < H^d by positivity),
      div_le_div_iff_of_pos_right (by positivity)] at h
    rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact h

variable {X Z Q : Type*} {G : Q → Type*} [∀ q, Fintype (G q)] [∀ q, DecidableEq (G q)]

/-- Number of tests used by the coloring, including one total per color and tile. -/
def testCount (C Z : Type*) [Fintype C] [Fintype Z] [Fintype Q]
    (G : Q → Type*) [∀ q, Fintype (G q)] : ℝ :=
  (Fintype.card C : ℝ) * Fintype.card Z * ((∑ q, (Fintype.card (G q) : ℝ))+1)

/-- The same coloring works simultaneously on all tiles and classes.
The function w is zero outside each indicated rough subset. -/
structure Laws {C : Type*} (z : X → 𝓞 F) (s : Z → Finset X) (r : ∀ q, X → G q)
    (c : HeightOneSpectrum (𝓞 F) → C) (w : C → Z → X → ℝ) (cap error : ℝ) : Prop where
  off : ∀ i t x, x ∉ s t → w i t x = 0
  atom : ∀ i t x, 0 ≤ w i t x ∧ w i t x ≤ cap
  total : ∀ i t, ∑ x ∈ s t, w i t x = 1
  color : ∀ i t x, w i t x ≠ 0 → ∀ p : HeightOneSpectrum (𝓞 F),
    z x ∈ p.asIdeal → c p = i
  pairwise : ∀ i j, i ≠ j → ∀ t u x y, w i t x ≠ 0 → w j u y ≠ 0 → IsCoprime (z x) (z y)
  residue : ∀ i t q (v : G q),
    |(∑ x ∈ (s t).filter (fun x => r q x = v), w i t x) - 1 / Fintype.card (G q)| ≤ error
  abundance : ∀ i t q (v : G q),
    1 / (Fintype.card (G q) : ℝ) - error ≤
    ((((s t).filter (fun x => r q x = v)).filter (fun x => 0 < w i t x)).card : ℝ) * cap

variable [Fintype X] [DecidableEq X] [Fintype Z] [Fintype Q] [∀ q, Nonempty (G q)]

/-- From uniform uncolored counts and a numerical variance bound to all
tile conclusions. N is the size of a full tile, not the number of rough points. -/
theorem construct (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C]
    (z : X → 𝓞 F) (hz : Function.Injective z) (s : Z → Finset X) (r : ∀ q, X → G q)
    {W A H N L δ : ℝ} {K : ℕ}
    (hW : 1 < W) (hA : 0 ≤ A) (hH : 0 < H) (hN : 0 < N) (hL : 0 < L)
    (hδ : 0 < δ) (hd : δ ≤ 1/(4*L))
    (hn : ∀ x, z x ≠ 0)
    (hcut : ∀ x (p : HeightOneSpectrum (𝓞 F)), z x ∈ p.asIdeal → W ≤ (Ideal.absNorm p.asIdeal : ℝ))
    (hb : ∀ x, ∀ σ : F →+* ℂ, ‖σ (algebraMap (𝓞 F) F (z x))‖ ≤ A*H)
    (hK : (A*H)^Module.finrank ℚ F < W^(K+1))
    (hrough : ∀ t, 1/L - δ ≤ ((s t).card : ℝ)/N)
    (hclass : ∀ t q, ∃ model : ℝ, ∀ v : G q,
      |(((s t).filter fun x => r q x = v).card : ℝ)/N-model| ≤ δ)
    (ht : testCount C Z G * ((Fintype.card C : ℝ)^K *
      (((4*A)^Module.finrank ℚ F)^2 * (idealSum F / Real.sqrt W))) <
      (δ*N/H^Module.finrank ℚ F)^2) :
    ∃ c : HeightOneSpectrum (𝓞 F) → C, ∃ w : C → Z → X → ℝ,
      Laws z s r c w (2*L*(Fintype.card C:ℝ)^K/N) (8*L*δ) := by
  let J := (C × Z) × Option (Σ q, G q)
  let test : J → Finset X := fun j =>
    match j.2 with
    | none => s j.1.2
    | some ⟨q,v⟩ => (s j.1.2).filter fun x => r q x = v
  have hcount : (Fintype.card J : ℝ) = testCount C Z G := by
    simp only [J, Fintype.card_prod, Fintype.card_option, Fintype.card_sigma, testCount,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  obtain ⟨c,R,hR,hcolor,hdisc⟩ := colored z hz (fun j : J => j.1.1) test
    hW hA hH hN hδ hn hcut hb hK (by rw [hcount]; exact ht)
  let w : C → Z → X → ℝ := fun i t => law (s t) N (R i)
  have ht₀ (i : C) (t : Z) :
      1/(2*L) ≤ (∑ x ∈ s t, R i x)/N :=
    total_lower hL hd (hrough t) (hdisc ((i,t),none))
  have hatom (i : C) (t : Z) (x : X) :
      0 ≤ w i t x ∧ w i t x ≤ 2*L*(Fintype.card C:ℝ)^K/N :=
    law_atom (s t) (R i) hN hL (by positivity) (hR i) (ht₀ i t) x
  have hc (i : C) (t : Z) (x : X) (hx : w i t x ≠ 0) :
      ∀ p : HeightOneSpectrum (𝓞 F), z x ∈ p.asIdeal → c p = i := by
    apply hcolor i x
    intro h
    exact hx (by simp [w,law,h])
  have hr (i : C) (t : Z) (q : Q) (v : G q) :
      |(∑ x ∈ (s t).filter (fun x => r q x = v), w i t x) - 1/Fintype.card (G q)| ≤ 8*L*δ := by
    obtain ⟨model,hm⟩ := hclass t q
    unfold w
    rw [law_sum (s t) N (R i) _ (filter_subset _ _)]
    exact ratio hL hd (hrough t) (hdisc ((i,t),none))
      (by exact_mod_cast Fintype.card_pos (α := G q))
      (centered (s t) (r q) hm v) (hdisc ((i,t),some ⟨q,v⟩))
  refine ⟨c, w, ?_, hatom, ?_, hc, ?_, hr, ?_⟩
  · intro i t x hx
    exact if_neg hx
  · intro i t
    unfold w
    rw [law_sum (s t) N (R i) _ (Subset.refl _)]
    exact div_self (ne_of_gt (lt_of_lt_of_le (by positivity) (ht₀ i t)))
  · intro i j hij t u x y hx hy
    exact coprime (hn x) fun p hp hq => hij ((hc i t x hx p hp).symm.trans (hc j u y hy p hq))
  · intro i t q v
    exact support_lower _ (w i t) (hatom i t) (hr i t q v)

end Arithmetic
end TileLaws
#print axioms TileLaws.centered
#print axioms TileLaws.total_lower
#print axioms TileLaws.ratio
#print axioms TileLaws.law_sum
#print axioms TileLaws.law_atom
#print axioms TileLaws.support_lower
#print axioms TileLaws.coprime
#print axioms TileLaws.colored
#print axioms TileLaws.construct

namespace TileLaws
open Filter Real

private theorem rescaled {t M H : ℝ} (d : ℕ) (hH : 0 < H)
    (hm : H * exp (-t^2/(32*((d:ℝ)+1))) ≤ M) :
    exp (-(t^2)/32) * H^d ≤ M^d := by
  have h₁ : -(t^2)/32 ≤ (d:ℝ) * (-t^2/(32*((d:ℝ)+1))) := by
    field_simp
    nlinarith [sq_nonneg t]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm d)
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm (H^d)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h₁) (by positivity)

private theorem variance_scale {m D B : ℝ} (d t : ℕ)
    (hm : 0 ≤ m) (hD : 0 ≤ D)
    (ht : 1 ≤ (t:ℝ))
    (hg : 8 * ((10*(d:ℝ)+1)*m + D + 2*(B+4)) < t)
    (M J : ℝ)
    (hM : exp (10*(t:ℝ)^3) * exp (-((t:ℝ)^2)/(32*((d:ℝ)+1))) ≤ M)
    (hj : J ≤ exp ((t:ℝ)^2/4)) :
    J * (m^((10*d+1)*t) * (D / Real.sqrt (exp ((t:ℝ)^2)))) <
      (exp (-(B+4)*(t:ℝ))*M^d/(exp (10*(t:ℝ)^3))^d)^2 := by
  set u := (t:ℝ)
  have hu : 0 < u := zero_lt_one.trans_le ht
  let k := (10*d+1)*t
  have h₁ : m^k ≤ exp ((k:ℝ)*m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hm (by linarith only [Real.add_one_le_exp m]) k
  have h₂ : D ≤ exp D := by linarith only [Real.add_one_le_exp D]
  have h₃ : J * (m^k * (D / Real.sqrt (exp (u^2)))) ≤
      exp (u^2/4) * (exp ((k:ℝ)*m) * (exp D / exp (u^2/2))) := by
    rw [Real.exp_half]
    exact mul_le_mul hj (mul_le_mul h₁
      (div_le_div_of_nonneg_right h₂ (by positivity)) (by positivity) (by positivity))
      (by positivity) (by positivity)
  have h₄ : exp (u^2/4) * (exp ((k:ℝ)*m) * (exp D / exp (u^2/2))) <
      (exp (-(B+4)*u - u^2/32))^2 := by
    rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul, Real.exp_lt_exp]
    have hk : (k : ℝ) = (10*(d:ℝ)+1)*u := by simp [k,u]
    rw [hk]
    push_cast
    nlinarith only [mul_lt_mul_of_pos_right hg hu, mul_le_mul_of_nonneg_left ht hD,
      sq_nonneg u]
  apply lt_of_lt_of_le (h₃.trans_lt h₄)
  apply pow_le_pow_left₀ (by positivity)
  rw [le_div_iff₀ (by positivity), sub_eq_add_neg, ← neg_div, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rescaled d (by positivity) hM) (by positivity)

/-- A single lower bound on M and upper bound on the number of tests
are sufficient at the manuscript scales. The constant A bounds the box,
B is the target exponent of residue equidistribution. -/
theorem eventual (F : Type) [Field F] [NumberField F] (C : Type*) [Fintype C]
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∀ᶠ t : ℕ in Filter.atTop,
      let d := Module.finrank ℚ F
      let L := Real.exp (t:ℝ)
      let H := Real.exp (10*(t:ℝ)^3)
      let W := Real.exp ((t:ℝ)^2)
      let K := (10*d+1)*t
      let δ := Real.exp (-(B+4)*(t:ℝ))
      δ ≤ 1/(4*L) ∧ 8*L*δ ≤ Real.exp (-B*(t:ℝ)) ∧ (A*H)^d < W^(K+1) ∧
      ∀ (M J : ℝ), H * Real.exp (-((t:ℝ)^2)/(32*((d:ℝ)+1))) ≤ M → 0 ≤ J →
        J ≤ Real.exp ((t:ℝ)^2/4) →
        J * ((Fintype.card C : ℝ)^K * (((4*A)^d)^2 * (idealSum F / Real.sqrt W))) <
          (δ*M^d/H^d)^2 := by
  let d := Module.finrank ℚ F
  let D := ((4*A)^d)^2 * idealSum F
  let m := (Fintype.card C : ℝ)
  have hcast : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (eventually_ge_atTop (4:ℝ)),
    hcast.eventually (eventually_gt_atTop ((d:ℝ)*A)),
    hcast.eventually (eventually_gt_atTop (8 * ((10*(d:ℝ)+1)*m + D + 2*(B+4))))]
    with t ht hbox hg
  dsimp only
  set u := (t : ℝ)
  have hu : 1 ≤ u := by linarith
  have hu' : 0 ≤ u := zero_le_one.trans hu
  have he : 8*exp u*exp (-(B+4)*u) ≤ exp (-B*u) := by
    rw [mul_assoc, ← Real.exp_add, ← le_div_iff₀ (by positivity), ← Real.exp_sub]
    linarith only [ht,Real.add_one_le_exp (-B*u-(u+ -(B+4)*u))]
  refine ⟨?_, he, ?_, ?_⟩
  · have hs : exp (-B*u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [le_div_iff₀ (by positivity)]
    linarith only [he.trans hs]
  · have ha : A ≤ exp A := by linarith only [Real.add_one_le_exp A]
    apply lt_of_le_of_lt (pow_le_pow_left₀ (show 0 ≤ A * exp (10*u^3) by positivity)
      (mul_le_mul_of_nonneg_right ha (by positivity)) d)
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_lt_exp]
    push_cast
    have hpow : u ≤ u^3 := by simpa only [pow_one] using pow_le_pow_right₀ hu (by decide : 1 ≤ 3)
    change (d:ℝ) * (A + 10 * u^3) < ((10*(d:ℝ)+1)*u+1) * u^2
    nlinarith only [hpow,hbox,sq_nonneg u]
  · intro M J hM _ hj
    have hsum : 0 ≤ idealSum F := tsum_nonneg fun _ => by positivity
    have hD : 0 ≤ D := mul_nonneg (sq_nonneg _) hsum
    rw [← mul_div_assoc]
    exact variance_scale d t (by positivity : 0 ≤ (Fintype.card C : ℝ)) hD hu hg M J hM hj

end TileLaws
#print axioms TileLaws.eventual
