import Mathlib

/-!
# Uniform passage from product counts to Lipschitz tests

For a nonempty compact Z with finitely many coordinates in the unit
interval, use tensor Bernstein polynomials. A grid node need not belong
to the image of Z. Its coefficient is evaluated at a nearest point
instead. No rectangular cutoff, boundary estimate, or extension theorem
is needed for the Lipschitz conclusion.
-/
noncomputable section
open Finset
open scoped unitInterval
namespace BernsteinCount
variable {D : Type*} [Fintype D] [DecidableEq D]

abbrev Grid (D : Type*) (n : ℕ) := D → Fin (n+1)

def weight (n : ℕ) (x : D → I) (k : Grid D n) : ℝ := ∏ i, bernstein n (k i) (x i)

theorem total (n : ℕ) (x : D → I) : ∑ k, weight n x k = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ => Fin (n+1)) (fun i j => bernstein n j (x i))]
  simp

theorem first (n : ℕ) (x : D → I) (i : D) (g : Fin (n+1) → ℝ) :
    (∑ k, g (k i) * weight n x k) = ∑ j, g j * bernstein n j (x i) := by
  let h : D → Fin (n+1) → ℝ := fun l j => (if l = i then g j else 1) * bernstein n j (x l)
  have h₁ (k : Grid D n) : g (k i) * weight n x k = ∏ l, h l (k l) := by
    unfold h weight
    rw [prod_mul_distrib]
    simp
  simp_rw [h₁]
  rw [← Fintype.prod_sum (κ := fun _ => Fin (n+1)) h, Finset.prod_eq_single i]
  · simp [h]
  · intro l _ hl
    simp [h,hl]
  · simp

def distSq (n : ℕ) (x : D → I) (k : Grid D n) : ℝ :=
  ∑ i, ((x i : ℝ) - (bernstein.z (k i) : ℝ))^2

theorem variance {n : ℕ} (hn : n ≠ 0) (x : D → I) :
    (∑ k, distSq n x k * weight n x k) ≤ (Fintype.card D : ℝ) / (4 * n) := by
  simp only [distSq, Finset.sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : D, (1:ℝ)/(4*n) := by
      refine sum_le_sum fun i _ => ?_
      rw [first n x i (fun j => ((x i : ℝ) - (bernstein.z j : ℝ))^2), bernstein.variance hn]
      have h : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
      field_simp
      nlinarith [sq_nonneg ((x i : ℝ) - 1/2)]
    _ = _ := by simp [div_eq_mul_inv]

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (p : D → C(Z,I))

def loc (z : Z) : D → I := fun j => p j z

def atom (n : ℕ) (k : Grid D n) : C(Z,ℝ) where
  toFun z := weight n (loc p z) k
  continuous_toFun := by unfold weight loc; fun_prop

omit [DecidableEq D] [Nonempty Z] in
theorem sample (n : ℕ) (k : Grid D n) [Nonempty Z] :
    ∃ y : Z, ∀ z : Z, distSq n (loc p y) k ≤ distSq n (loc p z) k := by
  have hc : Continuous (fun z => distSq n (loc p z) k) := by
    unfold distSq loc
    fun_prop
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  exact ⟨y,fun z => hy (Set.mem_univ z)⟩

theorem approximation {n : ℕ} (hn : n ≠ 0) (f : C(Z,ℝ))
    (hf : ∀ z, |f z| ≤ 1)
    (lip : ∀ z y, (f z - f y)^2 ≤ ∑ i, ((p i z : ℝ) - (p i y : ℝ))^2) :
    ∃ a : Grid D n → ℝ, (∀ k, |a k| ≤ 1) ∧
      ∀ z, |f z - (∑ k, a k • atom p n k : C(Z,ℝ)) z| ≤
            Real.sqrt (Fintype.card D / (n:ℝ)) := by
  choose y hy using fun k => sample p n k
  refine ⟨fun k => f (y k),fun k => hf _,fun z => ?_⟩
  let w := weight n (loc p z)
  let d := fun k => f z - f (y k)
  have hw (k) : 0 ≤ w k := prod_nonneg fun _ _ => bernstein_nonneg
  have hsum : ∑ k, w k = 1 := total n _
  have hdiff (k) : (d k)^2 ≤ 4 * distSq n (loc p z) k := by
    refine le_trans (lip z (y k)) ?_
    calc
      _ ≤ 2 * distSq n (loc p z) k + 2 * distSq n (loc p (y k)) k := by
        unfold distSq loc
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        nlinarith [sq_nonneg ((p i z : ℝ) + (p i (y k) : ℝ) - 2 * (bernstein.z (k i) : ℝ))]
      _ ≤ _ := by linarith only [hy k z]
  let m := ∑ k, d k * w k
  have hvar : 0 ≤ ∑ k, ((d k - m)^2 * w k) :=
    sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hw k)
  have hm : m^2 ≤ ∑ k, d k ^ 2 * w k := by
    have he : ∑ k, ((d k - m)^2 * w k) =
        ∑ k, d k ^ 2 * w k - 2*m*(∑ k, d k * w k) + m^2*(∑ k,w k) := by
      rw [mul_sum, show m^2 * (∑ k,w k) = ∑ k, m^2 * w k from Finset.mul_sum _ _ _, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [he, hsum] at hvar
    change 0 ≤ _ - 2*m*m + m^2*1 at hvar
    linarith only [hvar]
  have heq : f z - (∑ k, f (y k) • atom p n k : C(Z,ℝ)) z = m := by
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    change f z - (∑ k, f (y k) * w k) = ∑ k, (f z - f (y k)) * w k
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hsum, mul_one]
  rw [heq]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  calc
    _ ≤ _ := hm
    _ ≤ 4 * ∑ k, distSq n (loc p z) k * w k := by
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hdiff k) (hw k)
    _ ≤ 4 * (Fintype.card D / (4 * (n:ℝ))) :=
      mul_le_mul_of_nonneg_left (variance hn (loc p z)) (by norm_num)
    _ = _ := by ring


def Positive (L : C(Z,ℝ) →ₗ[ℝ] ℝ) := ∀ f : C(Z,ℝ), (∀ z, 0 ≤ f z) → 0 ≤ L f

omit [CompactSpace Z] [Nonempty Z] in
theorem positive_error (L : C(Z,ℝ) →ₗ[ℝ] ℝ) (h : Positive L) (f g : C(Z,ℝ))
    {e : ℝ} (he : ∀ z, |f z - g z| ≤ e) : |L f - L g| ≤ e * L 1 := by
  have h₁ := h (e • (1:C(Z,ℝ)) - (f-g)) (by
    intro z
    simpa using sub_nonneg.mpr (abs_le.mp (he z)).2)
  have h₂ := h (e • (1:C(Z,ℝ)) + (f-g)) (by
    intro z
    simpa [add_comm] using neg_le_iff_add_nonneg.mp (abs_le.mp (he z)).1)
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Positive linear functionals may depend on the frozen values.
The estimate is simultaneous for all tests, including tests chosen after
the assignment. The sum of the masses is the only norm input. -/
theorem transfer {n : ℕ} (hn : n ≠ 0)
    (L R : C(Z,ℝ) →ₗ[ℝ] ℝ) (hL : Positive L) (hR : Positive R)
    {δ : ℝ} (test : ∀ k, |L (atom p n k) - R (atom p n k)| ≤ δ)
    (f : C(Z,ℝ)) (hf : ∀ z, |f z| ≤ 1)
    (lip : ∀ z y, (f z - f y)^2 ≤ ∑ i, ((p i z : ℝ) - (p i y : ℝ))^2) :
    |L f - R f| ≤ ((n:ℝ)+1)^Fintype.card D * δ +
      Real.sqrt (Fintype.card D / (n:ℝ)) * (L 1 + R 1) := by
  obtain ⟨a,ha,he⟩ := approximation p hn f hf lip
  let s : C(Z,ℝ) := ∑ k, a k • atom p n k
  have hb : |L s - R s| ≤ ((n:ℝ)+1)^Fintype.card D * δ := by
    unfold s
    rw [map_sum,map_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Grid D n, δ := by
        refine sum_le_sum fun k _ => ?_
        rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ha k)).trans (test k)
      _ = _ := by simp [Grid]
  have hl : |L f - L s| ≤ _ := positive_error L hL f s he
  have hr : |R f - R s| ≤ _ := positive_error R hR f s he
  rw [mul_add (Real.sqrt _)]
  apply abs_le.mpr
  constructor <;> linarith only [ (abs_le.mp hl).1, (abs_le.mp hl).2,
    (abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hb).1,(abs_le.mp hb).2 ]


omit [CompactSpace Z] [Nonempty Z] in
theorem mass (n : ℕ) (L R : C(Z,ℝ) →ₗ[ℝ] ℝ)
    {δ : ℝ} (test : ∀ k, |L (atom p n k) - R (atom p n k)| ≤ δ) :
    |L 1 - R 1| ≤ ((n:ℝ)+1)^Fintype.card D * δ := by
  have h1 : (∑ k, atom p n k) = 1 := by
    ext z
    rw [ContinuousMap.sum_apply]
    exact total n _
  rw [← h1,map_sum,map_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun k _ => test k)).trans_eq
    (by simp [Grid]))

/-- A single requested precision U ≥ 1, with degree n ≥ D U² and
single-product error at most 1 / (U (n+1)^D). Only the reference mass
bound is required. -/
theorem precision {n : ℕ} (hn : n ≠ 0)
    (L R : C(Z,ℝ) →ₗ[ℝ] ℝ) (hL : Positive L) (hR : Positive R)
    {U B : ℝ} (hu : 1 ≤ U) (degree : Fintype.card D * U^2 ≤ (n:ℝ)) (hb : R 1 ≤ B)
    (test : ∀ k, |L (atom p n k) - R (atom p n k)| ≤
        1 / (U * ((n:ℝ)+1)^Fintype.card D))
    (f : C(Z,ℝ)) (hf : ∀ z, |f z| ≤ 1)
    (lip : ∀ z y, (f z - f y)^2 ≤ ∑ i, ((p i z : ℝ) - (p i y : ℝ))^2) :
    |L f - R f| ≤ (2*B + 2) / U := by
  have u : 0 < U := zero_lt_one.trans_le hu
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hδ : ((n:ℝ)+1)^Fintype.card D * (1 / (U * ((n:ℝ)+1)^Fintype.card D)) = 1/U := by
    field_simp
  have hsum := mass p n L R test
  rw [hδ] at hsum
  have hi : L 1 + R 1 ≤ 2 * B + 1 := by
    linarith only [(abs_le.mp hsum).2,hb,one_div_le_one_div_of_le zero_lt_one hu,
      (show (1:ℝ) / 1 = 1 by norm_num)]
  have hrad : Real.sqrt (Fintype.card D / (n:ℝ)) ≤ 1/U := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_pow,one_pow,div_le_div_iff₀ hn' (by positivity),one_mul]
    exact degree
  have ht := transfer p hn L R hL hR test f hf lip
  rw [hδ] at ht
  have hmass : 0 ≤ L 1 + R 1 := add_nonneg (hL _ (fun _ => zero_le_one)) (hR _ (fun _ => zero_le_one))
  exact ht.trans ((add_le_add le_rfl (mul_le_mul hrad hi hmass (by positivity))).trans_eq
    (by ring))

end BernsteinCount
#print axioms BernsteinCount.total
#print axioms BernsteinCount.variance
#print axioms BernsteinCount.sample
#print axioms BernsteinCount.approximation
#print axioms BernsteinCount.transfer
#print axioms BernsteinCount.mass
#print axioms BernsteinCount.precision
