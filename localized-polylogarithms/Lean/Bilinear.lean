import FourierCount
import CommonSlope

/-!
# Bilinear localization and extraction of a common slope

We replace the short block's L¹ times L∞ estimate by its squared L² norm.
This gives the estimate for grouped products when only their energy is known.
The shift and character calculations are those of WeightFive.FourierCount.
-/
noncomputable section

open Finset WeightFive.FourierCount

namespace Bilinear

variable {d R I J K P : Type*} [Fintype d] [CommRing R] [DecidableEq R]
  [Fintype I] [Fintype J] [Fintype K] [Fintype P] [DecidableEq P]

/-- A weighted difference estimate with no pointwise bound on the weights. -/
theorem correlation (v : J → R) (hv : Function.Injective v) (D : Finset R)
    (hD : ∀ j k, v j - v k ∈ D) (f : R → ℝ) (hf : ∀ w, 0 ≤ f w) (b : J → ℂ) :
    (∑ j, ∑ k, ‖b j‖ * ‖b k‖ * f (v j - v k)) ≤
      (∑ j, ‖b j‖ ^ 2) * ∑ w ∈ D, f w := by
  have left : (∑ j, ∑ k, ‖b j‖ ^ 2 * f (v j - v k)) ≤
      (∑ j, ‖b j‖ ^ 2) * ∑ w ∈ D, f w := by
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (difference_sum v hv D hD f hf j) (sq_nonneg _)
  have right : (∑ j, ∑ k, ‖b k‖ ^ 2 * f (v j - v k)) ≤
      (∑ j, ‖b j‖ ^ 2) * ∑ w ∈ D, f w := by
    rw [sum_comm, sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    let g : J → R := fun j => v j - v k
    have inj : Function.Injective g := fun _ _ h => hv (sub_left_inj.mp h)
    calc
      _ = ∑ w ∈ univ.image g, f w := (sum_image inj.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun j _ => hD j k))
        (fun w _ _ => hf w)
  calc
    _ ≤ ∑ j, ∑ k, (‖b j‖ ^ 2 * f (v j - v k) + ‖b k‖ ^ 2 * f (v j - v k)) / 2 := by
      refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
      have h := mul_nonneg (sq_nonneg (‖b j‖ - ‖b k‖)) (hf (v j - v k))
      linarith
    _ ≤ _ := by simp only [← sum_div, sum_add_distrib]; linarith

variable (e : R →+ (d → ℤ))

theorem square_energy (u : I → R) (v : J → R)
    (b : J → ℂ) (A : R) (t : UnitAddTorus d)
    (W : I → ℝ) (hW : ∀ i, 0 ≤ W i)
    (hv : Function.Injective v) (D : Finset R) (hD : ∀ j k, v j - v k ∈ D) :
    ∑ i, W i * ‖poly e (fun j => A * u i * v j) b t‖ ^ 2 ≤
      (∑ j, ‖b j‖ ^ 2) * ∑ w ∈ D, ‖cutoff e u W A t w‖ := by
  let M := ∑ i, W i * ‖poly e (fun j => A * u i * v j) b t‖ ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (sq_nonneg _)
  have eq : M = ‖(M : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
  change M ≤ _
  rw [eq]
  unfold M
  rw [expand]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (correlation v hv D hD (fun w => ‖cutoff e u W A t w‖) (fun _ => norm_nonneg _) b))
  refine sum_le_sum fun j _ => (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]

/-- Averaged bilinear bound with two squared energies. -/
theorem bilinear_energy (M U : ℕ) [NeZero U] (r : P → R)
    (u : I → R) (v : J → R) (x : K → R) (a : I → ℂ) (b : J → ℂ)
    (A : R) (t : UnitAddTorus d)
    (cover : ∀ p : Fin M → P → Fin U, ∃ f : I ↪ K, ∀ i, x (f i) + walk r p = u i)
    (hv : Function.Injective v) (D : Finset R) (hD : ∀ j k, v j - v k ∈ D)
    (h : R → P) :
    ‖∑ i, a i * poly e (fun j => A * u i * v j) b t‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * ((∑ j, ‖b j‖ ^ 2) *
        ((Fintype.card K : ℝ) * ∑ w ∈ D,
          (3 / (1 + U * ‖phase e (A * r (h w) * w) t - 1‖)) ^ M)) := by
  let T := Fin M → P → Fin U
  let g := fun y : R => poly e (fun j => A * y * v j) b t
  have h₀ := cauchy a (fun i => g (u i)) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ => le_rfl)
  simp only [one_mul] at h₀
  refine h₀.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hc : 0 < (Fintype.card T : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Fin M → P → Fin U))
  apply le_of_mul_le_mul_left _ hc
  refine (sweep_energy u x (fun p : T => walk r p) g cover).trans ?_
  refine (square_energy e (fun q : T × K => x q.2 + walk r q.1) v b A t
    (fun _ => 1) (fun _ => zero_le_one) hv D hD).trans ?_
  rw [mul_left_comm (Fintype.card T : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => translate_cutoff e M U r x A t w (h w)


/-- Explicit integral-basis bilinear estimate for the two free grouped blocks. -/
theorem lattice_energy (M U L : ℕ) [NeZero U] (r : Module.Basis P ℤ R)
    (u : I → R) (v : J → R) (a : I → ℂ) (b : J → ℂ)
    (A : R) (t : UnitAddTorus d)
    (hu : Function.Injective u) (huL : ∀ i j, |r.equivFun (u i) j| ≤ (L : ℤ))
    (hv : Function.Injective v) (D : Finset R) (hD : ∀ j k, v j - v k ∈ D)
    (h : R → P) :
    ‖∑ i, a i * poly e (fun j => A * u i * v j) b t‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * ((∑ j, ‖b j‖ ^ 2) *
        (((2*(L + M*U)+1 : ℕ) : ℝ)^Fintype.card P * ∑ w ∈ D,
          (3 / (1 + U * ‖phase e (A * r (h w) * w) t - 1‖)) ^ M)) := by
  have h₀ := bilinear_energy e M U r u v (lattice r (L + M*U)) a b A t
    (cover_box r u hu L huL) hv D hD h
  rw [box_card, Nat.cast_pow] at h₀
  exact h₀


/-- Retain only the nonzero differences whose scaled defect is small. -/
def good (D : Finset R) (δ : R → ℝ) (T : ℝ) : Finset R :=
  D.filter fun w => w ≠ 0 ∧ δ w ≤ T

/-- One diagonal term plus a uniform tail, with the original kernel
retained on every good difference for the subsequent packing argument. -/
theorem tail (D : Finset R) (δ : R → ℝ) (hδ : ∀ w, 0 ≤ δ w)
    (M : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (∑ w ∈ D, (3 / (1 + δ w)) ^ M) ≤
      3 ^ M + D.card * (3 / (1+T)) ^ M + ∑ w ∈ good D δ T, (3 / (1 + δ w)) ^ M := by
  rw [good, sum_filter]
  have hd (w : R) : (3 / (1 + δ w)) ^ M ≤ 3 ^ M :=
    pow_le_pow_left₀ (by have := hδ w; positivity)
      (div_le_self (by norm_num) (le_add_of_nonneg_right (hδ w))) _
  calc
    _ ≤ ∑ w ∈ D, ((if w = 0 then (3:ℝ) ^ M else 0) + (3 / (1+T)) ^ M +
        (if w ≠ 0 ∧ δ w ≤ T then (3 / (1 + δ w)) ^ M else 0)) := by
      refine sum_le_sum fun w _ => ?_
      by_cases hw : w = 0
      · rw [if_pos hw, if_neg (fun h => h.1 hw), add_zero]
        exact (hd w).trans (le_add_of_nonneg_right (by positivity))
      rw [if_neg hw, zero_add]
      by_cases hs : δ w ≤ T
      · rw [if_pos ⟨hw, hs⟩]
        exact le_add_of_nonneg_left (by positivity)
      rw [if_neg (fun h => hs h.2), add_zero]
      exact pow_le_pow_left₀ (by have := hδ w; positivity)
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by linarith)) _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq']
      split
      · exact le_rfl
      · exact add_le_add (add_le_add (by positivity) le_rfl) le_rfl

/-- Above the squared threshold, at least half of the mass remains
on good differences if the sum of the diagonal and tail costs at most half. -/
theorem mass (D : Finset R) (δ : R → ℝ) (hδ : ∀ w, 0 ≤ δ w)
    (M : ℕ) {T C q : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (large : q ≤ C * ∑ w ∈ D, (3 / (1 + δ w)) ^ M)
    (small : C * (3 ^ M + D.card * (3 / (1+T)) ^ M) ≤ q / 2) :
    q ≤ 2 * C * ∑ w ∈ good D δ T, (3 / (1 + δ w)) ^ M := by
  have h := large.trans (mul_le_mul_of_nonneg_left (tail D δ hδ M hT) hC)
  rw [mul_add] at h
  linarith

/-- The resulting quantitative count, with all powers of 3 displayed. -/
theorem many (D : Finset R) (δ : R → ℝ) (hδ : ∀ w, 0 ≤ δ w)
    (M : ℕ) {T C q : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (large : q ≤ C * ∑ w ∈ D, (3 / (1 + δ w)) ^ M)
    (small : C * (3 ^ M + D.card * (3 / (1+T)) ^ M) ≤ q / 2) :
    q ≤ 2 * C * 3 ^ M * (good D δ T).card := by
  refine (mass D δ hδ M hT hC large small).trans ?_
  rw [mul_assoc (2*C), mul_comm ((3:ℝ) ^ M), ← nsmul_eq_mul, ← sum_const]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun w _ => ?_) (by positivity)
  exact pow_le_pow_left₀ (by have := hδ w; positivity)
    (div_le_self (by norm_num) (le_add_of_nonneg_right (hδ w))) _

section Center

variable {F E σ : Type*} [Field F] [NormedField E]

/-- From a lower bound on the localized sum to one rational center.
The map ι includes the ring of integers in the field, and l chooses
a lattice approximant. This uses an explicit strict numerical separation
from the squared determinant count rather than an asymptotic comparison. -/
theorem center (D : Finset R) (δ : R → ℝ) (hδ : ∀ w, 0 ≤ δ w)
    (M : ℕ) {T C q : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (large : q ≤ C * ∑ w ∈ D, (3 / (1 + δ w)) ^ M)
    (small : C * (3 ^ M + D.card * (3 / (1+T)) ^ M) ≤ q / 2)
    (ι : R →+* F) (hi : Function.Injective ι) (l : R → F)
    (ρ : σ → F →+* E) (α : σ → E) (Λ : AddSubgroup F)
    {A : R} (hA : A ≠ 0) {V ε : ℝ} (Z : Finset F)
    (gap : 2 * C * 3 ^ M * (Z.card : ℝ) ^ 2 < q)
    (bounded : ∀ z ∈ Λ, (∀ i, ‖ρ i z‖ ≤ 2 * V * ε) → z ∈ Z)
    (act : ∀ w ∈ D, ∀ z ∈ Λ, ι w * z ∈ Λ)
    (lattice : ∀ w ∈ good D δ T, l w ∈ Λ)
    (size : ∀ w ∈ D, ∀ i, ‖ρ i (ι w)‖ ≤ V)
    (approx : ∀ w ∈ good D δ T, ∀ i,
      ‖ρ i (l w) - ρ i (ι A) * α i * ρ i (ι w)‖ ≤ ε) :
    ∃! θ : F, ∀ w ∈ good D δ T, l w / ι w = ι A * θ ∧ ι w * (ι A * θ) ∈ Λ ∧
      ∀ i, ‖ρ i (ι A)‖ * ‖α i - ρ i θ‖ * ‖ρ i (ι w)‖ ≤ ε := by
  classical
  let pairs := fun w => (ι w, l w)
  have inj : Function.Injective pairs := fun _ _ h => hi (congrArg Prod.fst h)
  have count : Z.card ^ 2 < ((good D δ T).image pairs).card := by
    rw [card_image_of_injective _ inj]
    have lt := gap.trans_le (many D δ hδ M hT hC large small)
    by_contra! hn
    have hn' : ((good D δ T).card : ℝ) ≤ (Z.card : ℝ) ^ 2 := by exact_mod_cast hn
    exact lt.not_ge (mul_le_mul_of_nonneg_left hn' (by positivity))
  have nz (w : R) (hw : w ≠ 0) : ι w ≠ 0 := fun h => hw (hi (h.trans ι.map_zero.symm))
  have mem (w : R) (hw : w ∈ good D δ T) : w ∈ D := (mem_filter.mp hw).1
  have h := CommonSlope.common_center ρ α Λ (nz A hA) count bounded
    (by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
      exact act w (mem w hw))
    (by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
      exact lattice w hw)
    (by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
      exact nz w (mem_filter.mp hw).2.1)
    (by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
      exact size w (mem w hw))
    (by
      intro p hp
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
      exact approx w hw)
  simpa only [forall_mem_image, pairs] using h

omit [CommRing R] [DecidableEq R] in
private theorem envelope {x y z C q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (D : Finset R) (M : ℕ) (δ η : R → ℝ) (hδ : ∀ w, 0 ≤ δ w) (hη : ∀ w ∈ D, δ w ≤ η w)
    (energy : x * y * z ≤ C)
    (large : q ≤ x * (y * (z * ∑ w ∈ D, (3/(1+η w))^M))) :
    0 ≤ C ∧ q ≤ C * ∑ w ∈ D, (3/(1+δ w))^M := by
  have hC := (mul_nonneg (mul_nonneg hx hy) hz).trans energy
  refine ⟨hC, large.trans ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  apply mul_le_mul energy _ _ hC
  · refine sum_le_sum fun w hw => ?_
    have hw' := hδ w
    have he := hw'.trans (hη w hw)
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by simpa using hη w hw)) _
  · exact sum_nonneg fun w hw => by have := (hδ w).trans (hη w hw); positivity

/-- Full finite localization step at one frequency. The defect δ may be
the chord defect times the integer box side U, or any nonnegative lower
bound for it. The hypotheses on l and ρ encode the conversion from that
defect to lattice approximation, separate from the character calculation. -/
theorem lattice_center (M U L : ℕ) [NeZero U] (r : Module.Basis P ℤ R)
    (u : I → R) (v : J → R) (a : I → ℂ) (b : J → ℂ)
    (A : R) (t : UnitAddTorus d)
    (hu : Function.Injective u) (huL : ∀ i j, |r.equivFun (u i) j| ≤ (L : ℤ))
    (hv : Function.Injective v) (D : Finset R) (hD : ∀ j k, v j - v k ∈ D)
    (h : R → P) (δ : R → ℝ) (hδ : ∀ w, 0 ≤ δ w)
    (defect : ∀ w ∈ D, δ w ≤ U * ‖phase e (A * r (h w) * w) t - 1‖)
    {T C q : ℝ} (hT : 0 ≤ T)
    (energy : (∑ i, ‖a i‖ ^ 2) * (∑ j, ‖b j‖ ^ 2) *
      (((2*(L + M*U)+1 : ℕ) : ℝ)^Fintype.card P) ≤ C)
    (large : q ≤ ‖∑ i, a i * poly e (fun j => A * u i * v j) b t‖ ^ 2)
    (small : C * (3 ^ M + D.card * (3 / (1+T)) ^ M) ≤ q / 2)
    (ι : R →+* F) (hi : Function.Injective ι) (l : R → F)
    (ρ : σ → F →+* E) (α : σ → E) (Λ : AddSubgroup F)
    (hA : A ≠ 0) {V ε : ℝ} (Z : Finset F)
    (gap : 2 * C * 3 ^ M * (Z.card : ℝ) ^ 2 < q)
    (bounded : ∀ z ∈ Λ, (∀ i, ‖ρ i z‖ ≤ 2 * V * ε) → z ∈ Z)
    (act : ∀ w ∈ D, ∀ z ∈ Λ, ι w * z ∈ Λ)
    (lattice : ∀ w ∈ good D δ T, l w ∈ Λ)
    (size : ∀ w ∈ D, ∀ i, ‖ρ i (ι w)‖ ≤ V)
    (approx : ∀ w ∈ good D δ T, ∀ i,
      ‖ρ i (l w) - ρ i (ι A) * α i * ρ i (ι w)‖ ≤ ε) :
    ∃! θ : F, ∀ w ∈ good D δ T, l w / ι w = ι A * θ ∧ ι w * (ι A * θ) ∈ Λ ∧
      ∀ i, ‖ρ i (ι A)‖ * ‖α i - ρ i θ‖ * ‖ρ i (ι w)‖ ≤ ε := by
  have he := large.trans (lattice_energy e M U L r u v a b A t hu huL hv D hD h)
  have h₁ : 0 ≤ ∑ i, ‖a i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ ∑ j, ‖b j‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₃ : 0 ≤ (((2*(L + M*U)+1 : ℕ) : ℝ)^Fintype.card P) := pow_nonneg (Nat.cast_nonneg _) _
  have hb := envelope h₁ h₂ h₃ D M δ
    (fun w => U * ‖phase e (A * r (h w) * w) t - 1‖) hδ defect energy he
  exact center D δ hδ M hT hb.1 hb.2 small ι hi l ρ α Λ hA Z gap bounded act lattice size approx

end Center

end Bilinear

#print axioms Bilinear.correlation
#print axioms Bilinear.square_energy
#print axioms Bilinear.bilinear_energy
#print axioms Bilinear.lattice_energy
#print axioms Bilinear.tail
#print axioms Bilinear.mass
#print axioms Bilinear.many
#print axioms Bilinear.center
#print axioms Bilinear.lattice_center

