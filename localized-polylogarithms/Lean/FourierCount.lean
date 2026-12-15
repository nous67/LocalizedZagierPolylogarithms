import Mathlib

/-!
# The exact torus count on the lattice of algebraic integers

Use an integral basis to identify the additive character torus with a
product of circles, with probability Haar measure. All Fourier sums are
finite. The indexing types can be products of unfrozen label sets.
-/

noncomputable section

open MeasureTheory UnitAddTorus NumberField
open scoped ComplexConjugate

namespace WeightFive.FourierCount

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d R : Type*} [Fintype d] [CommRing R]

/-- Haar probability on the coordinate torus. -/
def prob (d : Type*) [Fintype d] : Measure (UnitAddTorus d) := volume

instance : IsProbabilityMeasure (prob d) := inferInstanceAs (IsProbabilityMeasure
  (volume : Measure (UnitAddTorus d)))

variable (e : R →+ (d → ℤ))

def phase (u : R) (t : UnitAddTorus d) : ℂ := mFourier (e u) t

theorem phase_continuous (u : R) : Continuous (phase e u) := (mFourier (e u)).continuous

theorem phase_add (u v : R) (t : UnitAddTorus d) :
    phase e (u+v) t = phase e u t * phase e v t := by
  simp only [phase, map_add, mFourier_add]

theorem phase_neg (u : R) (t : UnitAddTorus d) :
    phase e (-u) t = conj (phase e u t) := by
  simp only [phase, map_neg, mFourier_neg]

theorem phase_zero (t : UnitAddTorus d) : phase e 0 t = 1 := by
  simp [phase, mFourier_zero]

theorem phase_orthogonal [DecidableEq R] (he : Function.Injective e) (u : R) :
    ∫ t, phase e u t ∂prob d = if u = 0 then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) 0 (e u)
  simp only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  have iff : (0 : d → ℤ) = e u ↔ u = 0 := by rw [eq_comm]; exact (map_eq_zero_iff e he)
  simpa only [phase, prob, iff] using h


variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- A finite sum, retaining repeated frequencies. -/
def poly (u : I → R) (a : I → ℂ) (t : UnitAddTorus d) : ℂ :=
  ∑ i, a i * phase e (u i) t

theorem continuous_poly (u : I → R) (a : I → ℂ) : Continuous (poly e u a) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul (phase_continuous e (u i))

theorem integral_poly [DecidableEq R] (he : Function.Injective e) (u : I → R) (a : I → ℂ) :
    ∫ t, poly e u a t ∂prob d = ∑ i, if u i = 0 then a i else 0 := by
  unfold poly
  rw [integral_finset_sum _ (fun i _ =>
    (continuous_const.mul (phase_continuous e (u i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, phase_orthogonal e he]
  split <;> simp

theorem poly_mul (u : I → R) (v : J → R) (a : I → ℂ) (b : J → ℂ) (t : UnitAddTorus d) :
    poly e u a t * poly e v b t =
      poly e (fun ij : I × J => u ij.1 + v ij.2) (fun ij => a ij.1 * b ij.2) t := by
  unfold poly
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phase_add]
  ring

theorem conj_poly (u : I → R) (a : I → ℂ) (t : UnitAddTorus d) :
    conj (poly e u a t) = poly e (fun i => -u i) (fun i => conj (a i)) t := by
  simp only [poly, map_sum, map_mul, phase_neg]

/-- Orthogonality converts the count of a signed equation into a torus integral.
The minus sign of the third group can be included in its coefficient. -/
theorem count [DecidableEq R] (he : Function.Injective e)
    (u : I → R) (v : J → R) (w : K → R)
    (a : I → ℂ) (b : J → ℂ) (c : K → ℂ) :
    ∫ t, poly e u a t * poly e v b t * poly e w c t ∂prob d =
      ∑ i, ∑ j, ∑ k, if u i + v j + w k = 0 then a i * b j * c k else 0 := by
  simp_rw [poly_mul, integral_poly e he, Fintype.sum_prod_type]

/-- Orthogonality also controls a single group's energy, allowing repeated values. -/
theorem collisions [DecidableEq R] (he : Function.Injective e)
    (u : I → R) (a : I → ℂ) :
    ((∫ t, ‖poly e u a t‖ ^ 2 ∂prob d : ℝ) : ℂ) =
      ∑ i, ∑ j, if u i = u j then a i * conj (a j) else 0 := by
  rw [← integral_complex_ofReal]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, conj_poly, poly_mul,
    integral_poly e he, Fintype.sum_prod_type, ← sub_eq_add_neg, sub_eq_zero]

theorem parseval (he : Function.Injective e)
    (u : I → R) (hu : Function.Injective u) (a : I → ℂ) :
    ∫ t, ‖poly e u a t‖ ^ 2 ∂prob d = ∑ i, ‖a i‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [collisions e he]
  simp [hu.eq_iff, Complex.mul_conj, Complex.normSq_eq_norm_sq]


section Bilinear

/-- Cauchy with an arbitrary nonnegative majorant for the first support.
The first alphabet here can include the entire support of the cutoff. -/
theorem cauchy (a g : I → ℂ) (W : I → ℝ) (hW : ∀ i, 0 ≤ W i)
    (hA : ∀ i, a i ≠ 0 → 1 ≤ W i) :
    ‖∑ i, a i * g i‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * ∑ i, W i * ‖g i‖ ^ 2 := by
  classical
  let s := Finset.univ.filter (fun i => a i ≠ 0)
  have eq : (∑ i, a i * g i) = ∑ i ∈ s, a i * g i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have hz : a i = 0 := by simpa [s] using hi
    rw [hz, zero_mul]
  rw [eq]
  calc
    _ ≤ (∑ i ∈ s, ‖a i‖ * ‖g i‖) ^ 2 := by
      simp_rw [← norm_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖g i‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ _ := by
      refine mul_le_mul (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun i _ _ => sq_nonneg _) ?_ (by positivity) (by positivity)
      calc
        _ ≤ ∑ i ∈ s, W i * ‖g i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact le_mul_of_one_le_left (sq_nonneg _) (hA i (Finset.mem_filter.mp hi).2)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          fun i _ _ => mul_nonneg (hW i) (sq_nonneg _)

/-- Fourier sum of the first cutoff at a multiple of the frequency. -/
def cutoff (u : I → R) (W : I → ℝ) (A : R) (t : UnitAddTorus d) (w : R) : ℂ :=
  poly e (fun i => A * u i * w) (fun i => W i) t

/-- Exact expansion before taking norms. -/
theorem expand (u : I → R) (v : J → R) (W : I → ℝ) (b : J → ℂ)
    (A : R) (t : UnitAddTorus d) :
    ((∑ i, W i * ‖poly e (fun j => A * u i * v j) b t‖ ^ 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, b j * conj (b k) * cutoff e u W A t (v j - v k) := by
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, conj_poly, poly_mul, poly, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cutoff, poly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub, sub_eq_add_neg]
  ring

/-- Each translated difference set is injective when products are grouped. -/
theorem difference_sum [DecidableEq R]
    (v : J → R) (hv : Function.Injective v) (D : Finset R)
    (hD : ∀ j k, v j - v k ∈ D) (f : R → ℝ) (hf : ∀ w, 0 ≤ f w) (j : J) :
    ∑ k, f (v j - v k) ≤ ∑ w ∈ D, f w := by
  let g : J → R := fun k => v j - v k
  have inj : Function.Injective g := fun _ _ h => hv (sub_right_inj.mp h)
  calc
    _ = ∑ w ∈ Finset.univ.image g, f w := (Finset.sum_image inj.injOn).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => hf w)
      intro w hw
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
      exact hD j k

/-- The square estimate after inserting a majorant. -/
theorem square_le [DecidableEq R] (u : I → R) (v : J → R)
    (b : J → ℂ) (A : R) (t : UnitAddTorus d)
    (W : I → ℝ) (hW : ∀ i, 0 ≤ W i)
    (hv : Function.Injective v) (D : Finset R) (hD : ∀ j k, v j - v k ∈ D)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j, ‖b j‖ ≤ B) :
    ∑ i, W i * ‖poly e (fun j => A * u i * v j) b t‖ ^ 2 ≤
      (∑ j, ‖b j‖) * B * ∑ w ∈ D, ‖cutoff e u W A t w‖ := by
  let M := ∑ i, W i * ‖poly e (fun j => A * u i * v j) b t‖ ^ 2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (sq_nonneg _)
  have eq : M = ‖(M : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
  change M ≤ _
  rw [eq]
  unfold M
  rw [expand, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, ‖b j‖ * B * ‖cutoff e u W A t (v j - v k)‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _)) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (difference_sum v hv D hD _ (fun w => norm_nonneg _) j)
        (mul_nonneg (norm_nonneg _) hB)

/-- The finite bilinear estimate before the archimedean Poisson bound.
Products in the second block have already been grouped. -/
theorem bilinear [DecidableEq R] (u : I → R) (v : J → R)
    (a : I → ℂ) (b : J → ℂ) (A : R) (t : UnitAddTorus d)
    (W : I → ℝ) (hW : ∀ i, 0 ≤ W i) (hA : ∀ i, a i ≠ 0 → 1 ≤ W i)
    (hv : Function.Injective v) (D : Finset R) (hD : ∀ j k, v j - v k ∈ D)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j, ‖b j‖ ≤ B) :
    ‖∑ i, a i * poly e (fun j => A * u i * v j) b t‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * ((∑ j, ‖b j‖) * B * ∑ w ∈ D, ‖cutoff e u W A t w‖) := by
  refine (cauchy a _ W hW hA).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact square_le e u v b A t W hW hv D hD hB hb

end Bilinear


/-- Global energy of a test with at most M representatives of any value,
a uniform atom bound B, and the ungrouped total variation. -/
theorem energy_le [DecidableEq R] (he : Function.Injective e)
    (u : I → R) (a : I → ℂ) (M : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hM : ∀ i, (Finset.univ.filter (fun j => u i = u j)).card ≤ M)
    (ha : ∀ i, ‖a i‖ ≤ B) :
    ∫ t, ‖poly e u a t‖ ^ 2 ∂prob d ≤ (∑ i, ‖a i‖) * ((M : ℝ) * B) := by
  let E := ∫ t, ‖poly e u a t‖ ^ 2 ∂prob d
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have eq : E = ‖(E : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE]
  change E ≤ _
  rw [eq]
  unfold E
  rw [collisions e he, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_filter]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j => u i = u j), ‖a i‖ * B := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (ha j) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM i)) hB) (norm_nonneg _)

section Integers

variable (F : Type*) [Field F] [NumberField F]

abbrev Axis := Module.Free.ChooseBasisIndex ℤ (𝓞 F)

def coords : 𝓞 F →+ (Axis F → ℤ) :=
  (RingOfIntegers.basis F).equivFun.toLinearMap.toAddMonoidHom

theorem coords_injective : Function.Injective (coords F) :=
  (RingOfIntegers.basis F).equivFun.injective

/-- The three constants can each include any prescribed frozen factors. -/
theorem frozen [DecidableEq (𝓞 F)] (A B C : 𝓞 F)
    (u : I → 𝓞 F) (v : J → 𝓞 F) (w : K → 𝓞 F)
    (a : I → ℂ) (b : J → ℂ) (c : K → ℂ) :
    (∫ t, poly (coords F) (fun i => A * u i) a t *
      poly (coords F) (fun j => B * v j) b t *
      poly (coords F) (fun k => -C * w k) c t ∂prob (Axis F)) =
      ∑ i, ∑ j, ∑ k, if A * u i + B * v j = C * w k then a i * b j * c k else 0 := by
  simp_rw [count (coords F) (coords_injective F), neg_mul, ← sub_eq_add_neg, sub_eq_zero]

theorem grouped_energy (A : 𝓞 F) (hA : A ≠ 0)
    (u : I → 𝓞 F) (hu : Function.Injective u) (a : I → ℂ) :
    ∫ t, ‖poly (coords F) (fun i => A * u i) a t‖ ^ 2 ∂prob (Axis F) =
      ∑ i, ‖a i‖ ^ 2 :=
  parseval (coords F) (coords_injective F) _ (fun _ _ h => hu (mul_left_cancel₀ hA h)) a


/-- The actual count on free labels with the products of frozen labels
denoted by a₀, b₀, c₀. The weights may combine a probability mass
and a complex test function. -/
theorem free_products [DecidableEq (𝓞 F)] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {α : I → Type*} {β : J → Type*} {γ : K → Type*}
    [∀ i, Fintype (α i)] [∀ j, Fintype (β j)] [∀ k, Fintype (γ k)]
    (A B C a₀ b₀ c₀ : 𝓞 F)
    (u : ∀ i, α i → 𝓞 F) (v : ∀ j, β j → 𝓞 F) (w : ∀ k, γ k → 𝓞 F)
    (a : ∀ i, α i → ℂ) (b : ∀ j, β j → ℂ) (c : ∀ k, γ k → ℂ) :
    (∫ t, poly (coords F) (fun x : ∀ i, α i => A * a₀ * ∏ i, u i (x i))
          (fun x => ∏ i, a i (x i)) t *
      poly (coords F) (fun y : ∀ j, β j => B * b₀ * ∏ j, v j (y j))
          (fun y => ∏ j, b j (y j)) t *
      poly (coords F) (fun z : ∀ k, γ k => -(C * c₀) * ∏ k, w k (z k))
          (fun z => ∏ k, c k (z k)) t ∂prob (Axis F)) =
      ∑ x : ∀ i, α i, ∑ y : ∀ j, β j, ∑ z : ∀ k, γ k,
        if A * a₀ * (∏ i, u i (x i)) + B * b₀ * (∏ j, v j (y j)) =
            C * c₀ * (∏ k, w k (z k)) then
          (∏ i, a i (x i)) * (∏ j, b j (y j)) * (∏ k, c k (z k))
        else 0 := by
  classical
  exact frozen F (A*a₀) (B*b₀) (C*c₀)
    (fun x : ∀ i, α i => ∏ i, u i (x i))
    (fun y : ∀ j, β j => ∏ j, v j (y j))
    (fun z : ∀ k, γ k => ∏ k, w k (z k))
    (fun x => ∏ i, a i (x i)) (fun y => ∏ j, b j (y j)) (fun z => ∏ k, c k (z k))

end Integers


section Decay

theorem phase_unit (x : R) (t : UnitAddTorus d) : ‖phase e x t‖ = 1 := by
  simp only [phase, mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

theorem phase_sum (f : I → R) (t : UnitAddTorus d) :
    phase e (∑ i, f i) t = ∏ i, phase e (f i) t := by
  classical
  suffices ∀ s : Finset I, phase e (∑ i ∈ s, f i) t = ∏ i ∈ s, phase e (f i) t from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, phase_add, ih]

theorem phase_nat (n : ℕ) (x : R) (t : UnitAddTorus d) :
    phase e (n • x) t = (phase e x t)^n := by
  induction n with
  | zero => simp [phase_zero]
  | succ n ih => rw [succ_nsmul, phase_add, ih, pow_succ]

theorem phase_trivial (f : I → R) (t : UnitAddTorus d) :
    ‖∑ i, phase e (f i) t‖ ≤ (Fintype.card I : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [phase_unit]

theorem geom_decay (U : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖∑ k : Fin U, z ^ k.val‖ ≤ (U : ℝ) * (3 / (1 + U * ‖z - 1‖)) := by
  let y := ∑ k : Fin U, z ^ k.val
  have hy : ‖y‖ ≤ (U : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz]
  have hs : ‖y‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul]
    unfold y
    rw [Fin.sum_univ_eq_sum_range (fun k => z ^ k), geom_sum_mul]
    exact (norm_sub_le _ _).trans (by simp [norm_pow, hz]; norm_num)
  change ‖y‖ ≤ _
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) U)]

variable {P : Type*} [Fintype P] [DecidableEq P]

def shift (r : P → R) {U : ℕ} (s : P → Fin U) : R := ∑ i, (s i).val • r i

theorem box_decay (U : ℕ) (r : P → R) (t : UnitAddTorus d) (h : P) :
    ‖∑ s : P → Fin U, phase e (shift r s) t‖ ≤
      (Fintype.card (P → Fin U) : ℝ) * (3 / (1 + U * ‖phase e (r h) t - 1‖)) := by
  let z (i : P) (k : Fin U) := phase e (r i) t ^ k.val
  have ef : (∑ s : P → Fin U, phase e (shift r s) t) =
      ∏ i : P, ∑ k, z i k := by
    simp only [shift, phase_sum, phase_nat, z, Fintype.prod_sum]
  rw [ef, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ h)]
  have hsum (i : P) : ‖∑ k, z i k‖ ≤ (U : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [z, norm_pow, phase_unit]
  have hc : (Fintype.card (P → Fin U) : ℝ) =
      (U : ℝ) * ∏ _i ∈ Finset.univ.erase h, (U : ℝ) := by
    rw [Finset.mul_prod_erase Finset.univ (fun _ : P => (U : ℝ)) (Finset.mem_univ h)]
    simp
  rw [hc, mul_right_comm]
  exact mul_le_mul (geom_decay U _ (phase_unit e (r h) t))
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hsum i))
    (by positivity) (by positivity)

end Decay


section Sweep

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Independent translates in M rounds, using all coordinate directions in each round. -/
def walk (r : P → R) {M U : ℕ} (p : Fin M → P → Fin U) : R :=
  ∑ m, shift r (p m)

theorem phase_walk (M U : ℕ) (r : P → R) (t : UnitAddTorus d) (h : P) :
    ‖∑ p : Fin M → P → Fin U, phase e (walk r p) t‖ ≤
      (Fintype.card (Fin M → P → Fin U) : ℝ) *
      (3 / (1 + U * ‖phase e (r h) t - 1‖)) ^ M := by
  have eq : (∑ p : Fin M → P → Fin U, phase e (walk r p) t) =
      ∏ _m : Fin M, ∑ s : P → Fin U, phase e (shift r s) t := by
    simp only [walk, phase_sum, Fintype.prod_sum]
  rw [eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow]
  have hc : (Fintype.card (Fin M → P → Fin U) : ℝ) =
      (Fintype.card (P → Fin U) : ℝ) ^ M := by
    rw [Fintype.card_fun, Nat.cast_pow, Fintype.card_fin]
  rw [hc, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (box_decay e U r t h) M

theorem translate_cutoff (M U : ℕ) (r : P → R) (x : K → R)
    (A : R) (t : UnitAddTorus d) (w : R) (h : P) :
    ‖cutoff e (fun q : (Fin M → P → Fin U) × K => x q.2 + walk r q.1)
      (fun _ => 1) A t w‖ ≤
      (Fintype.card (Fin M → P → Fin U) : ℝ) *
      ((Fintype.card K : ℝ) * (3 / (1 + U * ‖phase e (A * r h * w) t - 1‖)) ^ M) := by
  let r' : P → R := fun i => A * r i * w
  have hp (p : Fin M → P → Fin U) : A * walk r p * w = walk r' p := by
    simp only [walk, shift, Finset.mul_sum, Finset.sum_mul, r', mul_smul_comm,
      smul_mul_assoc]
  have eq :
      cutoff e (fun q : (Fin M → P → Fin U) × K => x q.2 + walk r q.1)
        (fun _ => 1) A t w =
      (∑ p : Fin M → P → Fin U, phase e (walk r' p) t) *
        (∑ i, phase e (A * x i * w) t) := by
    rw [cutoff, poly, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_one, one_mul, mul_add, add_mul, hp, phase_add, mul_comm]
  rw [eq, norm_mul, mul_comm (Fintype.card K : ℝ), ← mul_assoc]
  exact mul_le_mul (phase_walk e M U r' t h) (phase_trivial e (fun i => A * x i * w) t)
    (norm_nonneg _) (by positivity)

/-- A single inclusion of the original support in each translated enlarged set is enough. -/
theorem sweep_energy {T : Type*} [Fintype T] (u : I → R) (x : K → R) (s : T → R)
    (g : R → ℂ) (cover : ∀ p, ∃ f : I ↪ K, ∀ i, x (f i) + s p = u i) :
    (Fintype.card T : ℝ) * (∑ i, ‖g (u i)‖ ^ 2) ≤
      ∑ q : T × K, (1 : ℝ) * ‖g (x q.2 + s q.1)‖ ^ 2 := by
  classical
  rw [Fintype.sum_prod_type, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨f, hf⟩ := cover p
  calc
    _ = ∑ k ∈ Finset.univ.image f, (1 : ℝ) * ‖g (x k + s p)‖ ^ 2 := by
      rw [Finset.sum_image f.injective.injOn]
      simp [hf]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => by positivity)

/-- Choose h(w) separately for each difference to maximize the chordal
character defect. This gives arbitrary polynomial decay without using
Poisson summation. The finite set K must cover all backwards translates
of the first support. For a box of radius U in the r-coordinates, the
box of radius (M+1)U suffices. -/
theorem bilinear_decay [DecidableEq R] (M U : ℕ) [NeZero U] (r : P → R)
    (u : I → R) (v : J → R) (x : K → R) (a : I → ℂ) (b : J → ℂ)
    (A : R) (t : UnitAddTorus d)
    (cover : ∀ p : Fin M → P → Fin U, ∃ f : I ↪ K, ∀ i, x (f i) + walk r p = u i)
    (hv : Function.Injective v) (D : Finset R) (hD : ∀ j k, v j - v k ∈ D)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j, ‖b j‖ ≤ B) (h : R → P) :
    ‖∑ i, a i * poly e (fun j => A * u i * v j) b t‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * ((∑ j, ‖b j‖) * B *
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
  refine (square_le e (fun q : T × K => x q.2 + walk r q.1) v b A t
    (fun _ => 1) (fun _ => zero_le_one) hv D hD hB hb).trans ?_
  rw [mul_left_comm (Fintype.card T : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => translate_cutoff e M U r x A t w (h w)


/-- The centered integer box of radius L. -/
abbrev Box (P : Type*) (L : ℕ) := P → Fin (2*L+1)

def lattice (r : Module.Basis P ℤ R) (L : ℕ) (x : Box P L) : R :=
  r.equivFun.symm (fun j => ((x j).val : ℤ) - L)

theorem box_card (L : ℕ) :
    Fintype.card (Box P L) = (2*L+1)^Fintype.card P := by
  simp [Box]

theorem shift_coord (r : Module.Basis P ℤ R) {U : ℕ} (s : P → Fin U) (j : P) :
    r.equivFun (shift r s) j = ((s j).val : ℤ) := by
  simp only [shift, map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply, Module.Basis.equivFun_self]
  simp

theorem walk_coord (r : Module.Basis P ℤ R) {M U : ℕ} (p : Fin M → P → Fin U) (j : P) :
    0 ≤ r.equivFun (walk r p) j ∧ r.equivFun (walk r p) j ≤ ((M*U : ℕ) : ℤ) := by
  simp only [walk, map_sum, Finset.sum_apply, shift_coord]
  refine ⟨Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _, ?_⟩
  calc
    _ ≤ ∑ _k : Fin M, (U : ℤ) := Finset.sum_le_sum fun k _ => by
      exact_mod_cast (p k j).isLt.le
    _ = _ := by simp

omit [Fintype I] in
/-- Concrete translates, in any integral basis. -/
theorem cover_box (r : Module.Basis P ℤ R) (u : I → R) (hu : Function.Injective u)
    (L : ℕ) (huL : ∀ i j, |r.equivFun (u i) j| ≤ (L : ℤ))
    {M U : ℕ} (p : Fin M → P → Fin U) :
    ∃ f : I ↪ Box P (L + M*U), ∀ i, lattice r (L + M*U) (f i) + walk r p = u i := by
  let N := L + M*U
  let y := fun i => u i - walk r p
  have bound (i : I) (j : P) :
      - (N : ℤ) ≤ r.equivFun (y i) j ∧ r.equivFun (y i) j ≤ (N : ℤ) := by
    obtain ⟨hl,hr⟩ := abs_le.mp (huL i j)
    obtain ⟨hs,ht⟩ := walk_coord r p j
    simp only [y, map_sub, Pi.sub_apply, N, Nat.cast_add]
    omega
  let f : I → Box P N := fun i j => ⟨(r.equivFun (y i) j + N).toNat, by
    have := bound i j
    omega⟩
  have hf (i : I) : lattice r N (f i) = y i := by
    apply r.equivFun.injective
    unfold lattice
    rw [LinearEquiv.apply_symm_apply]
    funext j
    have := bound i j
    change (((r.equivFun (y i) j + N).toNat : ℕ) : ℤ) - N = _
    omega
  have inj : Function.Injective f := by
    intro i i' eq
    have he : y i = y i' := by rw [← hf, ← hf, eq]
    exact hu (sub_left_inj.mp he)
  refine ⟨⟨f, inj⟩, fun i => ?_⟩
  change lattice r N (f i) + walk r p = u i
  rw [hf]
  exact sub_add_cancel _ _

/-- The discrete polynomial localization estimate, with no analytic
Fourier transform hypotheses. -/
theorem lattice_decay [DecidableEq R] (M U L : ℕ) [NeZero U] (r : Module.Basis P ℤ R)
    (u : I → R) (v : J → R) (a : I → ℂ) (b : J → ℂ)
    (A : R) (t : UnitAddTorus d)
    (hu : Function.Injective u) (huL : ∀ i j, |r.equivFun (u i) j| ≤ (L : ℤ))
    (hv : Function.Injective v) (D : Finset R) (hD : ∀ j k, v j - v k ∈ D)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j, ‖b j‖ ≤ B) (h : R → P) :
    ‖∑ i, a i * poly e (fun j => A * u i * v j) b t‖ ^ 2 ≤
      (∑ i, ‖a i‖ ^ 2) * ((∑ j, ‖b j‖) * B *
        (((2*(L + M*U)+1 : ℕ) : ℝ)^Fintype.card P * ∑ w ∈ D,
          (3 / (1 + U * ‖phase e (A * r (h w) * w) t - 1‖)) ^ M)) := by
  have h₀ := bilinear_decay e M U r u v (lattice r (L + M*U)) a b A t
    (cover_box r u hu L huL) hv D hD hB hb h
  rw [box_card, Nat.cast_pow] at h₀
  exact h₀

end Sweep

end WeightFive.FourierCount

