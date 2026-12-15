import ProductLaw
import FourierCount

/-!
# Fourier energy for products with prescribed factors

We group by the exact product before applying Parseval. The test can
depend on the full tuple, and frequencies need not be distinct. The
coefficient multiplying the product may include any prescribed nonzero
factors, with either sign.
-/
noncomputable section
open NumberField MeasureTheory Finset WeightFive.FourierCount
open scoped Classical
namespace GroupedEnergy

variable {F : Type} [Field F] [NumberField F]

section Grouping
variable {X : Type*} [Fintype X]

/-- Parseval indexed by distinct values, with no injectivity hypothesis
on the original map from tuples. -/
theorem grouped (p : X → 𝓞 F) (c : 𝓞 F) (hc : c ≠ 0) (a : X → ℂ) :
    (∫ t, ‖poly (coords F) (fun x => c * p x) a t‖ ^ 2 ∂prob (Axis F)) =
      ∑ v ∈ univ.image p, ‖∑ x with p x = v, a x‖ ^ 2 := by
  let V := univ.image p
  let G := fun v : 𝓞 F => ∑ x with p x = v, a x
  have hp : ∀ x ∈ univ, p x ∈ V := fun x hx => mem_image_of_mem p hx
  have he : poly (coords F) (fun x => c * p x) a =
      poly (coords F) (fun v : ↥V => c * v.val) (fun v => G v.val) := by
    funext t
    unfold poly
    rw [sum_coe_sort V (fun v => G v * phase (coords F) (c * v) t)]
    rw [← sum_fiberwise_of_maps_to hp]
    refine sum_congr rfl fun v _ => ?_
    rw [show G v = ∑ x with p x = v, a x from rfl, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    dsimp only
    rw [(mem_filter.mp hx).2]
  rw [he, grouped_energy F c hc (fun v : ↥V => v.val) Subtype.val_injective]
  exact sum_coe_sort V (fun v => ‖G v‖ ^ 2)

/-- The energy is bounded by the largest atom of the unweighted
pushforward law, also for a complex test varying along each fibre. -/
theorem of_atom (p : X → 𝓞 F) (c : 𝓞 F) (hc : c ≠ 0)
    (a : X → ℝ) (ha : ∀ x, 0 ≤ a x) (ht : ∑ x, a x = 1)
    {B : ℝ} (hb : ∀ v, (∑ x with p x = v, a x) ≤ B)
    (w : X → ℂ) (hw : ∀ x, ‖w x‖ ≤ 1) :
    (∫ t, ‖poly (coords F) (fun x => c * p x) (fun x => (a x:ℂ) * w x) t‖ ^ 2
      ∂prob (Axis F)) ≤ B := by
  rw [grouped p c hc]
  have hp : ∀ x ∈ univ, p x ∈ univ.image p := fun x hx => mem_image_of_mem p hx
  calc
    _ ≤ ∑ v ∈ univ.image p, B * ∑ x with p x = v, a x := by
      refine sum_le_sum fun v _ => ?_
      have h : ‖∑ x with p x = v, (a x:ℂ) * w x‖ ≤ ∑ x with p x = v, a x := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha x)]
        exact mul_le_of_le_one_right (ha x) (hw x)
      rw [sq]
      exact mul_le_mul (h.trans (hb v)) h (norm_nonneg _)
        ((sum_nonneg fun x _ => ha x).trans (hb v))
    _ = _ := by rw [← mul_sum, sum_fiberwise_of_maps_to hp, ht, mul_one]

end Grouping

/-- A per-value bound allowing different laws on the free labels. -/
theorem atom (A : Finset (𝓞 F)) (k : ℕ)
    {W l r H : ℝ} {K : ℕ} (hW : 1 < W) (hl : 0 < l) (hr : 0 ≤ r)
    (hH : 0 < H) (hK : (r*H)^Module.finrank ℚ F < W^(K+1))
    (hrough : ∀ x ∈ A, RoughPrime.rough F W x)
    (hbox : ∀ x ∈ A, ∀ σ : F →+* ℂ, l*H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
      ‖σ (algebraMap (𝓞 F) F x)‖ ≤ r*H)
    (a : Fin k → A → ℝ) {L : ℝ} (hL : 0 ≤ L) (ha : ∀ i y, 0 ≤ a i y ∧ a i y ≤ L)
    (v : 𝓞 F) :
    (∑ y : Fin k → ↥A with (∏ i, (y i).val) = v, ∏ i, a i (y i)) ≤
      (((TileWindow.centers F (r/l) 1 1).card:ℝ) * 2^(k*K))^k * L^k := by
  have h0 (y : 𝓞 F) (hy : y ∈ A) : y ≠ 0 := by
    intro hy0
    have h := (hbox y hy (Classical.arbitrary (F →+* ℂ))).1
    rw [hy0, map_zero, map_zero, norm_zero] at h
    exact (not_le_of_gt (mul_pos hl hH)) h
  have hc := ProductFibers.count A k v hW h0 hrough (fun y hy => (ProductFibers.norm_le
    (fun σ => (hbox y hy σ).2)).trans_lt hK) (GeneratorBound.count A hl hr hH hbox)
  let S := univ.filter fun y : Fin k → ↥A => (∏ i, (y i).val) = v
  calc
    _ ≤ ∑ _y ∈ S, L^k := by
      refine sum_le_sum fun y _ => ?_
      simpa using (prod_le_prod (s := (univ : Finset (Fin k)))
        (f := fun i => a i (y i)) (g := fun _ => L)
        (fun i _ => (ha i (y i)).1) (fun i _ => (ha i (y i)).2))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hL _)

/-- The global L² estimate for a free product with any fixed nonzero
coefficient and an arbitrary bounded test of all the free factors. -/
theorem box (A : Finset (𝓞 F)) (k : ℕ) (c : 𝓞 F) (hc : c ≠ 0)
    {W l r H : ℝ} {K : ℕ} (hW : 1 < W) (hl : 0 < l) (hr : 0 ≤ r)
    (hH : 0 < H) (hK : (r*H)^Module.finrank ℚ F < W^(K+1))
    (hrough : ∀ x ∈ A, RoughPrime.rough F W x)
    (hbox : ∀ x ∈ A, ∀ σ : F →+* ℂ, l*H ≤ ‖σ (algebraMap (𝓞 F) F x)‖ ∧
      ‖σ (algebraMap (𝓞 F) F x)‖ ≤ r*H)
    (a : Fin k → A → ℝ) {L : ℝ} (hL : 0 ≤ L) (ha : ∀ i y, 0 ≤ a i y ∧ a i y ≤ L)
    (ht : ∀ i, ∑ x, a i x = 1) (w : (Fin k → ↥A) → ℂ) (hw : ∀ y, ‖w y‖ ≤ 1) :
    (∫ t, ‖poly (coords F) (fun y : Fin k → ↥A => c * ∏ i, (y i).val)
       (fun y => ((∏ i, a i (y i) : ℝ) : ℂ) * w y) t‖ ^ 2 ∂prob (Axis F)) ≤
      (((TileWindow.centers F (r/l) 1 1).card:ℝ) * 2^(k*K))^k * L^k := by
  exact of_atom (fun y : Fin k → ↥A => ∏ i, (y i).val) c hc (fun y => ∏ i, a i (y i))
    (fun y => prod_nonneg fun i _ => (ha i (y i)).1) (ProductLaw.total A k a ht)
    (atom A k hW hl hr hH hK hrough hbox a hL ha) w hw

end GroupedEnergy
#print axioms GroupedEnergy.grouped
#print axioms GroupedEnergy.of_atom
#print axioms GroupedEnergy.atom
#print axioms GroupedEnergy.box
