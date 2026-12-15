import Bilinear
import IdealPacking
import TileScales

/-!
# Counting the determinants in the trace-dual lattice

The different clears denominators for the trace dual. In particular,
multiplication by the discriminant sends all possible determinants to
algebraic integers. This gives a bound uniform in the frequency and the
frozen values, even when the number field has complex places.
-/

noncomputable section
open NumberField Finset Filter Real
open scoped Classical

namespace SlopeCount

variable (F : Type) [Field F] [NumberField F]

/-- The inverse different as an additive subgroup of the number field. -/
def dual : AddSubgroup F :=
  (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F)).toAddSubgroup

theorem mem_dual (z : F) : z ∈ dual F ↔
    ∀ a : 𝓞 F, Algebra.trace ℚ F (z * algebraMap (𝓞 F) F a) ∈ (algebraMap ℤ ℚ).range := by
  change z ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F) ↔ _
  rw [Submodule.mem_traceDual]
  constructor
  · exact fun h a => h _ (Submodule.mem_one.mpr ⟨a,rfl⟩)
  · intro h a ha
    obtain ⟨y,rfl⟩ := Submodule.mem_one.mp ha
    exact h y

theorem stable (a : 𝓞 F) {z : F} (hz : z ∈ dual F) :
    algebraMap (𝓞 F) F a * z ∈ dual F := by
  rw [← Algebra.smul_def]
  exact (Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F)).smul_mem a hz

/-- Clearing denominators uses the actual trace pairing over ℚ. -/
theorem clear {z : F} (hz : z ∈ dual F) :
    ∃ x : 𝓞 F, algebraMap (𝓞 F) F x = (discr F : F) * z := by
  have h : (discr F : F) ∈ IsLocalization.coeSubmodule F (differentIdeal ℤ (𝓞 F)) :=
    (IsLocalization.mem_coeSubmodule _ _).mpr ⟨_,discr_mem_differentIdeal (K := F),by simp⟩
  rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem] at h
  exact Submodule.mem_one.mp (h z hz)

def bound (R : ℝ) := max 1 ((4 * (|(discr F : ℝ)| * R)) ^ Module.finrank ℚ F)

/-- A finite cover of the exact trace-dual points in an archimedean box.
The constant factor depends only on the number field. -/
theorem cover {R : ℝ} (hR : 0 ≤ R) :
    ∃ Z : Finset F, (Z.card : ℝ) ≤ bound F R ∧
      ∀ z ∈ dual F, (∀ v : InfinitePlace F, ‖v.embedding z‖ ≤ R) → z ∈ Z := by
  let I : Ideal (𝓞 F) := ⊤
  letI : Subsingleton (𝓞 F ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr rfl
  obtain ⟨hs,hc⟩ := IdealPacking.coset_box_set I top_ne_bot 0
    (fun _ => 0) (fun _ => |(discr F : ℝ)| * R) (fun _ => by positivity)
  refine ⟨hs.toFinset.image (fun x => algebraMap (𝓞 F) F x / (discr F : F)), ?_, ?_⟩
  · refine le_trans (Nat.cast_le.mpr card_image_le) ?_
    rw [Set.ncard_eq_toFinset_card _ hs, show Ideal.absNorm I = 1 from Ideal.absNorm_top,
      Nat.cast_one, mul_one, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq] at hc
    exact hc
  · intro z hz hb
    obtain ⟨x,hx⟩ := clear F hz
    refine mem_image.mpr ⟨x,hs.mem_toFinset.mpr ⟨Subsingleton.elim _ _, ?_⟩,?_⟩
    · intro v
      rw [sub_zero, hx, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_left (hb v) (abs_nonneg _)
    · rw [hx, mul_div_cancel_left₀]
      exact_mod_cast discr_ne_zero F

/-- The finite bilinear implication with the lattice, its action and its
cardinality supplied by the number field itself. -/
theorem center (D : Finset (𝓞 F)) (δ : 𝓞 F → ℝ) (hδ : ∀ w, 0 ≤ δ w)
    (M : ℕ) {T C q : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (large : q ≤ C * ∑ w ∈ D, (3 / (1 + δ w)) ^ M)
    (small : C * (3 ^ M + D.card * (3 / (1+T)) ^ M) ≤ q / 2)
    (l : 𝓞 F → F) (α : InfinitePlace F → ℂ) {A : 𝓞 F} (hA : A ≠ 0)
    {V ε : ℝ} (hV : 0 ≤ V) (hε : 0 ≤ ε)
    (gap : 2 * C * 3 ^ M * bound F (2 * V * ε) ^ 2 < q)
    (lattice : ∀ w ∈ Bilinear.good D δ T, l w ∈ dual F)
    (size : ∀ w ∈ D, ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ V)
    (approx : ∀ w ∈ Bilinear.good D δ T, ∀ v : InfinitePlace F,
      ‖v.embedding (l w) - v.embedding (algebraMap (𝓞 F) F A) * α v *
        v.embedding (algebraMap (𝓞 F) F w)‖ ≤ ε) :
    ∃! θ : F, ∀ w ∈ Bilinear.good D δ T,
      l w / algebraMap (𝓞 F) F w = algebraMap (𝓞 F) F A * θ ∧
      algebraMap (𝓞 F) F w * (algebraMap (𝓞 F) F A * θ) ∈ dual F ∧
      ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F A)‖ *
        ‖α v - v.embedding θ‖ * ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ ε := by
  obtain ⟨Z,hZ,hb⟩ := cover F (show 0 ≤ 2*V*ε by positivity)
  refine Bilinear.center D δ hδ M hT hC large small (algebraMap (𝓞 F) F)
    RingOfIntegers.coe_injective l (fun v : InfinitePlace F => v.embedding)
    α (dual F) hA Z ?_ hb (fun a _ _ h => stable F a h) lattice size approx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hZ _) (by positivity)) gap

/-- The localization threshold H^(1/10). -/
def scale (t : ℕ) := exp ((t:ℝ)^3)

theorem height (t : ℕ) : TileScales.height t = scale t ^ 10 := by
  rw [scale, ← Real.exp_nat_mul, TileScales.height]
  norm_num

private theorem grow {R K T : ℝ} (hR : 0 ≤ R) (hT : 1 ≤ T) (hr : R ≤ K*T) :
    bound F R ≤ bound F K * T ^ Module.finrank ℚ F := by
  have ht := one_le_pow₀ hT (n := Module.finrank ℚ F)
  unfold bound
  refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) ht) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans ht))
  rw [← mul_pow, mul_assoc 4, mul_assoc |(discr F : ℝ)|]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr (abs_nonneg _)) (by norm_num)) _

private theorem escape (d : ℕ) (hd : 0 < d) (B Δ : ℝ) :
    ∀ᶠ t : ℕ in atTop, exp (Δ*t) * B < (scale t ^ d)^7 := by
  have late (x : ℝ) : ∀ᶠ t : ℕ in atTop, x ≤ (t:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop x)
  filter_upwards [late 1, late B, late Δ] with t ht hb hδ
  have ht' : 1 ≤ scale t := one_le_exp (by positivity)
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (zero_le_one.trans ht')
    (show scale t ≤ scale t ^ d by simpa only [pow_one] using pow_le_pow_right₀ ht' hd) 7)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp B)) (exp_pos _).le) ?_
  rw [← exp_add, scale, ← Real.exp_nat_mul, exp_lt_exp]
  have hp : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
  have h₂ : (t:ℝ) ≤ (t:ℝ)^2 := by nlinarith
  have h₃ : (t:ℝ)^2 ≤ (t:ℝ)^3 := by
    exact pow_le_pow_right₀ ht (by decide : 2 ≤ 3)
  norm_num
  nlinarith [mul_le_mul_of_nonneg_right hδ hp]

private theorem ratio (d m t : ℕ) {X q Δ : ℝ}
    (hx : X * (TileScales.height t ^ d) ^ (m+1) ≤ exp (Δ*t))
    (hq : 1 ≤ q * (TileScales.height t ^ d) ^ m * scale t ^ d) :
    X * (scale t ^ d)^9 ≤ exp (Δ*t)*q := by
  let Y := (TileScales.height t ^ d) ^ m * scale t ^ d
  have hy : 0 < Y := by unfold Y TileScales.height scale; positivity
  apply (mul_le_mul_iff_left₀ hy).mp
  calc
    _ = X * (TileScales.height t ^ d) ^ (m+1) := by
      unfold Y
      rw [pow_succ (TileScales.height t ^ d), height, ← pow_mul (scale t) 10 d,
        mul_comm 10 d, pow_mul (scale t) d 10]
      ring
    _ ≤ exp (Δ*t) := hx
    _ ≤ exp (Δ*t)*q*Y := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (exp_pos _).le (by simpa only [Y,mul_assoc] using hq)

/-- Enough to discard the diagonal and the distant terms and to fit all
ordered determinant pairs strictly below the count of good differences.
Write d for the degree and m+1 for the length of the short block. -/
theorem controls (D₀ K Δ : ℝ) (hD₀ : 0 ≤ D₀) :
    ∀ᶠ t : ℕ in atTop, ∀ (m M n : ℕ) (C R q : ℝ),
      10 * Module.finrank ℚ F * (m+1) ≤ M → 0 ≤ C → 0 ≤ R → 0 < q →
      R ≤ K * scale t →
      (n:ℝ) ≤ D₀ * (TileScales.height t ^ Module.finrank ℚ F) ^ (m+1) →
      2*C*3^M * (TileScales.height t ^ Module.finrank ℚ F) ^ (m+1) ≤ exp (Δ*t) →
      1 ≤ q * (TileScales.height t ^ Module.finrank ℚ F) ^ m *
        scale t ^ Module.finrank ℚ F →
      C * (3^M + n * (3 / (1+scale t))^M) ≤ q/2 ∧
      2*C*3^M * bound F R ^ 2 < q := by
  let d := Module.finrank ℚ F
  let B := max (1+D₀) (bound F K ^ 2)
  filter_upwards [escape d Module.finrank_pos B Δ] with t h m M n C R q hM hC hR hq hr hn hx hy
  have ht : 1 ≤ scale t := one_le_exp (by positivity)
  have ht' : 0 < scale t := lt_of_lt_of_le zero_lt_one ht
  have hB : 0 ≤ B := le_trans (sq_nonneg _) (le_max_right _ _)
  have core : 2*C*3^M * (B * (scale t ^ d)^2) < q := by
    apply (mul_lt_mul_iff_left₀ (show 0 < (scale t ^ d) ^ 7 by positivity)).mp
    calc
      _ = (2*C*3^M * (scale t ^ d)^9) * B := by ring
      _ ≤ exp (Δ*t)*q*B := mul_le_mul_of_nonneg_right (ratio d m t hx hy) hB
      _ = q * (exp (Δ*t)*B) := by ring
      _ < _ := mul_lt_mul_of_pos_left h hq
  constructor
  · have hn' : (n:ℝ) ≤ D₀ * (1 + scale t)^M := by
      refine hn.trans (mul_le_mul_of_nonneg_left ?_ hD₀)
      rw [height, ← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ ht hM).trans
        (pow_le_pow_left₀ ht'.le (le_add_of_nonneg_left zero_le_one) _)
    have ht₀ : (n:ℝ) * (3 / (1+scale t))^M ≤ D₀ * 3^M := by
      refine (mul_le_mul_of_nonneg_right hn' (by positivity)).trans_eq ?_
      rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by positivity)]
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    refine le_trans ?_ core.le
    calc
      _ ≤ C * (3^M + D₀ * 3^M) * 2 := by gcongr
      _ = 2*C*3^M*(1+D₀) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans
        (le_mul_of_one_le_right hB (one_le_pow₀ (one_le_pow₀ ht)))) (by positivity)
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) core
    have hb : 0 ≤ bound F R := zero_le_one.trans (le_max_left _ _)
    refine (pow_le_pow_left₀ hb (grow F hR ht hr) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private theorem differences (t m : ℕ) {V A₀ : ℝ} (hV : 0 ≤ V)
    (hv : V ≤ A₀ * TileScales.height t ^ (m+1)) (D : Finset (𝓞 F))
    (size : ∀ w ∈ D, ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ V) :
    (D.card : ℝ) ≤ max 1 ((4*A₀)^Module.finrank ℚ F) *
      (TileScales.height t ^ Module.finrank ℚ F) ^ (m+1) := by
  have h := IdealPacking.coset_box ⊤ top_ne_bot D (fun _ _ _ _ => Submodule.mem_top)
    (fun _ => 0) (fun _ => V) (fun _ => hV) (fun w hw v => by
      rw [sub_zero]
      exact size w hw v)
  rw [Ideal.absNorm_top, Nat.cast_one, mul_one, prod_pow_eq_pow_sum,
    InfinitePlace.sum_mult_eq] at h
  have hH : 1 ≤ TileScales.height t := one_le_exp (by positivity)
  have h₁ := one_le_pow₀ (one_le_pow₀ hH (n := Module.finrank ℚ F)) (n := m+1)
  refine h.trans (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) h₁) ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans h₁))
  rw [← pow_mul (TileScales.height t), mul_comm (Module.finrank ℚ F) (m+1),
    pow_mul, ← mul_pow, mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hv (by norm_num)) _

/-- At all sufficiently large scales the bilinear lower bound forces
a unique rational center and leaves at least half the kernel mass on
the nonzero differences with small defect. All estimates are uniform
in the multiplier, the frequency and the approximating lattice points.

Here m+1 is the short length. The two normalized inequalities are the
energy bound with a fixed power of L and the squared threshold in §8.1.
The bound on ε uses only that the long length is at least m+1. -/
theorem uniform (A₀ B₀ Δ : ℝ) (hA₀ : 0 ≤ A₀) :
    ∀ᶠ t : ℕ in atTop, ∀ (m M : ℕ) (D : Finset (𝓞 F)) (δ : 𝓞 F → ℝ)
      (C V ε q : ℝ) (l : 𝓞 F → F) (α : InfinitePlace F → ℂ) (A : 𝓞 F),
      10 * Module.finrank ℚ F * (m+1) ≤ M →
      0 ≤ C → 0 ≤ V → 0 ≤ ε → 0 < q → A ≠ 0 → (∀ w, 0 ≤ δ w) →
      V ≤ A₀ * TileScales.height t ^ (m+1) →
      TileScales.height t ^ (m+1) * ε ≤ B₀ * scale t →
      2*C*3^M * (TileScales.height t ^ Module.finrank ℚ F) ^ (m+1) ≤ exp (Δ*t) →
      1 ≤ q * (TileScales.height t ^ Module.finrank ℚ F) ^ m *
        scale t ^ Module.finrank ℚ F →
      q ≤ C * (∑ w ∈ D, (3 / (1 + δ w)) ^ M) →
      (∀ w ∈ Bilinear.good D δ (scale t), l w ∈ dual F) →
      (∀ w ∈ D, ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ V) →
      (∀ w ∈ Bilinear.good D δ (scale t), ∀ v : InfinitePlace F,
        ‖v.embedding (l w) - v.embedding (algebraMap (𝓞 F) F A) * α v *
          v.embedding (algebraMap (𝓞 F) F w)‖ ≤ ε) →
      q ≤ 2*C * (∑ w ∈ Bilinear.good D δ (scale t), (3 / (1 + δ w)) ^ M) ∧
      ∃! θ : F, ∀ w ∈ Bilinear.good D δ (scale t),
        l w / algebraMap (𝓞 F) F w = algebraMap (𝓞 F) F A * θ ∧
        algebraMap (𝓞 F) F w * (algebraMap (𝓞 F) F A * θ) ∈ dual F ∧
        ∀ v : InfinitePlace F, ‖v.embedding (algebraMap (𝓞 F) F A)‖ *
          ‖α v - v.embedding θ‖ * ‖v.embedding (algebraMap (𝓞 F) F w)‖ ≤ ε := by
  let D₀ := max 1 ((4*A₀)^Module.finrank ℚ F)
  have hD₀ : 0 ≤ D₀ := zero_le_one.trans (le_max_left _ _)
  filter_upwards [controls F D₀ (2*A₀*B₀) Δ hD₀] with t h m M D δ C V ε q l α A
    hM hC hV hε hq hA hδ hv he hx hy large lattice size approx
  have hr : 2 * V * ε ≤ 2 * A₀ * B₀ * scale t := by
    calc
      _ ≤ 2 * (A₀ * TileScales.height t ^ (m+1)) * ε := by gcongr
      _ = (2 * A₀) * (TileScales.height t ^ (m+1) * ε) := by ring
      _ ≤ (2 * A₀) * (B₀ * scale t) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  obtain ⟨small,gap⟩ := h m M D.card C (2*V*ε) q hM hC (by positivity) hq hr
    (differences F t m hV hv D size) hx hy
  have ht : 0 ≤ scale t := (exp_pos _).le
  exact ⟨Bilinear.mass D δ hδ M ht hC large small,
    center F D δ hδ M ht hC large small l α hA hV hε gap lattice size approx⟩

end SlopeCount
#print axioms SlopeCount.mem_dual
#print axioms SlopeCount.stable
#print axioms SlopeCount.clear
#print axioms SlopeCount.cover
#print axioms SlopeCount.center
#print axioms SlopeCount.height
#print axioms SlopeCount.controls
#print axioms SlopeCount.uniform
