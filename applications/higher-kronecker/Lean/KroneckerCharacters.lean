import KroneckerVector
import Mathlib

/-! Character calculations for Lemma 2.1. We evaluate a character
on inverse labels. A translate by g therefore contributes χ(g).
The character list is supplied with distinctness and cardinality. -/
noncomputable section
open scoped Classical
open BBDR.Published
namespace HigherKronecker
namespace Characters

variable {G J K : Type} [Group G] [Fintype G] [Fintype J]
    [Field K] [CharZero K] (χ : J → G →* K)

def inverseTable (g : G) (j : J) : K := χ j g⁻¹ / Fintype.card G

omit [Fintype J] in
theorem orthogonal (sep : Function.Injective χ) (j k : J) :
    ∑ g, χ j g * inverseTable χ g k = if j = k then 1 else 0 := by
  have hc : (Fintype.card G : K) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  by_cases hj : j = k
  · subst k
    simp only [inverseTable, ← mul_div_assoc, ← map_mul, mul_inv_cancel, map_one]
    simp [hc]
  rw [if_neg hj]
  obtain ⟨a,ha⟩ : ∃ a : G, χ j a ≠ χ k a := by
    by_contra! h
    exact hj (sep (MonoidHom.ext h))
  let t := fun g => χ j g * inverseTable χ g k
  have he (g : G) : χ k a * t (a*g) = χ j a * t g := by
    have h : χ k a * χ k a⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    dsimp only [t,inverseTable]
    rw [mul_inv_rev,map_mul,map_mul]
    linear_combination (χ j a * χ j g * χ k g⁻¹ / (Fintype.card G:K)) * h
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => he g)
  rw [← Finset.mul_sum,← Finset.mul_sum,show ∑ g, t (a*g) = ∑ g, t g from
    Equiv.sum_comp (Equiv.mulLeft a) t] at eq
  exact (mul_eq_zero.mp (show (χ k a - χ j a) * (∑ g, t g) = 0 by
    rw [sub_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr ha.symm)

variable [Algebra ℚ K] (ι : K →ₐ[ℚ] ℂ)

def transform : (G → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun f j := ∑ a, ι (χ j a⁻¹) * f a
  map_add' f h := by funext j; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c f := by funext j; simp [Finset.mul_sum,mul_left_comm]

theorem injective (sep : Function.Injective χ) (card : Fintype.card G = Fintype.card J) :
    Function.Injective (transform χ ι) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [card])).mpr
  intro v
  refine ⟨fun a => ∑ k, ι (inverseTable χ a⁻¹ k) * v k,?_⟩
  funext j
  have e (k : J) : ∑ a, ι (χ j a⁻¹) * ι (inverseTable χ a⁻¹ k) = if j = k then 1 else 0 := by
    rw [show ∑ a, ι (χ j a⁻¹) * ι (inverseTable χ a⁻¹ k) =
        ∑ a, ι (χ j a) * ι (inverseTable χ a k) from
         Equiv.sum_comp (Equiv.inv G) (fun a => ι (χ j a) * ι (inverseTable χ a k))]
    simp only [← map_mul,← map_sum,orthogonal χ sep]
    split <;> simp
  change (∑ a, ι (χ j a⁻¹) * ∑ k, ι (inverseTable χ a⁻¹ k) * v k) = v j
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul,e]
  simp [ite_mul]

def realTransform : (G → ℝ) →ₗ[ℚ] (J → ℂ) where
  toFun f := transform χ ι (fun a => (f a : ℂ))
  map_add' f h := by funext j; simp [transform,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    funext j
    simp [transform,← Rat.cast_smul_eq_qsmul ℂ,← Rat.cast_smul_eq_qsmul ℝ,
      Finset.mul_sum,mul_left_comm]

omit [Fintype J] [CharZero K] in
theorem shift (f : G → ℝ) (j : J) (g : G) :
    realTransform χ ι (fun a => f (a*g)) j = ι (χ j g) * realTransform χ ι f j := by
  change (∑ a, ι (χ j a⁻¹) * (f (a*g) : ℂ)) =
    ι (χ j g) * ∑ a, ι (χ j a⁻¹) * (f a : ℂ)
  rw [← Equiv.sum_comp (Equiv.mulRight g) (fun a => ι (χ j a⁻¹) * (f a : ℂ)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change _ = ι (χ j g) * (ι (χ j (a*g)⁻¹) * (f (a*g) : ℂ))
  rw [← mul_assoc,← map_mul,← map_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

variable [IsGalois ℚ K] [FiniteDimensional ℚ K]

/-- Lemma 2.1 from the arithmetic ratio law. The tuple t consists of
the translates of a rational generator. Only coordinate equivariance
of these translates is required. -/
theorem special {H V : Type} [Field H] [NumberField H] [AddCommGroup V] [Module ℚ V]
    {i : ℕ} (σ : G → (H →+* ℂ)) (r : V →ₗ[ℚ] target H i) (deriv : G → ℝ)
    (sep : Function.Injective χ) (card : Fintype.card G = Fintype.card J)
    (u : J → K) (equiv : ∀ τ : K ≃ₐ[ℚ] K, ∃ e : Equiv.Perm J,
      (∀ g j, τ (χ j g) = χ (e j) g) ∧ ∀ j, τ (u j) = u (e j))
    (t : G → V)
    (translate : ∀ a g, axis H i (σ a) (r (t g)) = axis H i (σ (a*g)) (r (t 1)))
    (ratio : ∀ j, realTransform χ ι deriv j = ι (u j) * realTransform χ ι
      (fun a => sign i / (2*Real.pi)^(i+1) * axis H i (σ a) (r (t 1))) j) :
    SpecialVector σ r deriv := by
  let f := fun a => sign i / (2*Real.pi)^(i+1) * axis H i (σ a) (r (t 1))
  apply vector_of_ratios σ r deriv ι (fun j => χ j) (inverseTable χ)
    (orthogonal χ sep) u _ t (realTransform χ ι f) (realTransform χ ι) _ _ ratio
  · intro τ
    obtain ⟨e,hχ,hu⟩ := equiv τ
    exact ⟨e,fun g j => by simp [inverseTable,hχ],hu⟩
  · intro v w h
    have he := injective χ ι sep card (a₁ := fun a => (v a : ℂ)) (a₂ := fun a => (w a : ℂ)) h
    exact funext fun a => Complex.ofReal_injective (congrFun he a)
  · intro j g
    have e : (fun a => sign i / (2*Real.pi)^(i+1) * axis H i (σ a) (r (t g))) =
        fun a => f (a*g) := by
      funext a
      rw [translate a g]
    rw [e,shift]

end Characters
end HigherKronecker
#print axioms HigherKronecker.Characters.orthogonal
#print axioms HigherKronecker.Characters.injective
#print axioms HigherKronecker.Characters.shift
#print axioms HigherKronecker.Characters.special
