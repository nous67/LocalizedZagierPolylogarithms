import TraceLift

/-!
# The inverse estimate for real trace-dual coordinates

Expansion over all complex embeddings gives back every real coordinate.
Conjugate embeddings contribute the same absolute value, so bounds at the
chosen infinite places suffice.
-/

noncomputable section
open NumberField Finset WeightFive.FourierCount
open scoped Classical ComplexConjugate
namespace TraceLift
variable (F : Type) [Field F] [NumberField F]

def full (β : Axis F → ℝ) (σ : F →+* ℂ) : ℂ :=
  ∑ i, (β i : ℂ) * σ (dualBasis F i)

theorem norm_full (β : Axis F → ℝ) (σ : F →+* ℂ) :
    ‖full F β σ‖ = ‖lift F β (InfinitePlace.mk σ)‖ := by
  unfold lift
  rcases InfinitePlace.embedding_mk_eq σ with h | h
  · rw [h]
    rfl
  · have he : ∑ i, (β i : ℂ) * (InfinitePlace.mk σ).embedding (dualBasis F i) =
        conj (full F β σ) := by
      simp only [h, ComplexEmbedding.conjugate_coe_eq, full, map_sum, map_mul, Complex.conj_ofReal]
    rw [he, Complex.norm_conj]

/-- The trace of the real lift against x is the integral coordinate
pairing, with one term per complex embedding in the trace sum. -/
theorem pairing (β : Axis F → ℝ) (x : 𝓞 F) :
    (∑ σ : F →ₐ[ℚ] ℂ, full F β σ.toRingHom * σ (algebraMap (𝓞 F) F x)) =
      ∑ i, (β i : ℂ) * (coords F x i : ℂ) := by
  simp only [full, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : (∑ σ : F →ₐ[ℚ] ℂ, σ (dualBasis F i * algebraMap (𝓞 F) F x)) =
      (coords F x i : ℂ) := by
    rw [← trace_eq_sum_embeddings, trace_coord]
    exact (map_intCast (algebraMap ℚ ℂ) _)
  rw [← he, mul_sum]
  exact sum_congr rfl fun σ _ => by rw [map_mul, mul_assoc]; rfl

theorem recover (β : Axis F → ℝ) (i : Axis F) :
    (∑ σ : F →ₐ[ℚ] ℂ, full F β σ.toRingHom * σ (integralBasis F i)) = (β i : ℂ) := by
  simp_rw [integralBasis_apply]
  rw [pairing]
  have he : coords F (RingOfIntegers.basis F i) = Pi.single i 1 := by
    change (RingOfIntegers.basis F).equivFun (RingOfIntegers.basis F i) = _
    ext j
    rw [Module.Basis.equivFun_self]
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h]
  rw [he, sum_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

def lowerWidth := ∑ i, ∑ σ : F →ₐ[ℚ] ℂ, ‖σ (integralBasis F i)‖

theorem lowerWidth_nonneg : 0 ≤ lowerWidth F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

/-- Control in all the infinite places controls the sup norm of the
real dual coordinates. -/
theorem lower (β : Axis F → ℝ) : ‖β‖ ≤ lowerWidth F * ‖lift F β‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (lowerWidth_nonneg F) (norm_nonneg _))]
  intro i
  have hi : (∑ σ : F →ₐ[ℚ] ℂ, ‖σ (integralBasis F i)‖) ≤ lowerWidth F :=
    single_le_sum (f := fun j => ∑ σ : F →ₐ[ℚ] ℂ, ‖σ (integralBasis F j)‖)
      (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ i)
  rw [← Complex.norm_real, ← recover F β i]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
  rw [sum_mul]
  refine sum_le_sum fun σ _ => ?_
  rw [norm_mul, norm_full, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)

end TraceLift
#print axioms TraceLift.norm_full
#print axioms TraceLift.pairing
#print axioms TraceLift.recover
#print axioms TraceLift.lowerWidth_nonneg
#print axioms TraceLift.lower
