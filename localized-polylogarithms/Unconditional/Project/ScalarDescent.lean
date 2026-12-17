import Mathlib

/-! A rationality criterion for vectors in an embedded real vector space. -/
noncomputable section
open Module
namespace BBDR.ScalarDescent

theorem retract : ∃ p : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, p (q : ℝ) = q := by
  let f : ℚ →ₗ[ℚ] ℝ := Algebra.linearMap ℚ ℝ
  obtain ⟨p,h⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℝ).injective)
  exact ⟨p,fun q => DFunLike.congr_fun h q⟩

/-- An injective real linear map need not be defined over ℚ. If the
images of a basis and an additional vector all have rational coordinates,
the original vector has rational coordinates in the original basis. -/
theorem coordinates {I J U V : Type*} [Fintype I] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup V] [Module ℝ V]
    (a : Basis I ℝ U) (b : Basis J ℝ V) (f : U →ₗ[ℝ] V) (hf : Function.Injective f)
    (ha : ∀ i j, ∃ q : ℚ, b.coord j (f (a i)) = (q : ℝ))
    (x : U) (hx : ∀ j, ∃ q : ℚ, b.coord j (f x) = (q : ℝ)) :
    ∀ i, ∃ q : ℚ, a.coord i x = (q : ℝ) := by
  classical
  obtain ⟨p,hp⟩ := retract
  have hmul (c : ℝ) (q : ℚ) : (p (c * (q : ℝ)) : ℝ) = (p c : ℝ) * (q : ℝ) := by
    rw [mul_comm c, ← smul_eq_mul, Rat.cast_smul_eq_qsmul ℝ, map_smul, smul_eq_mul,
      Rat.cast_mul, mul_comm]
  have h : x = ∑ i, (p (a.repr x i) : ℝ) • a i := by
    apply hf
    apply b.repr.injective
    ext j
    change b.coord j (f x) = b.coord j (f _)
    have eq : b.coord j (f x) =
        ∑ i, a.repr x i * b.coord j (f (a i)) := by
      conv_lhs => rw [← a.sum_repr x]
      simp only [map_sum,map_smul,smul_eq_mul]
    have proj : (p (b.coord j (f x)) : ℝ) = b.coord j (f x) := by
      obtain ⟨q,hq⟩ := hx j
      rw [hq,hp]
    refine proj.symm.trans ?_
    rw [eq,map_sum,Rat.cast_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨q,hq⟩ := ha i j
    rw [map_smul,map_smul,smul_eq_mul,hq,hmul]
  intro i
  refine ⟨p (a.repr x i),?_⟩
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  simp

end BBDR.ScalarDescent
#print axioms BBDR.ScalarDescent.coordinates
