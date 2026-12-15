import TraceCenter

/-!
# Archimedean separation of lifted trace centers

The lifts may represent the same torus point. Only the two field elements
are assumed distinct. A common denominator ideal controls the product of
the distances at the infinite places, with the usual local multiplicities.
-/
noncomputable section
open NumberField Finset TorusExact
open scoped Classical
namespace TraceSeparation

variable (F : Type) [Field F] [NumberField F]

def constant : ℝ := (|(discr F : ℝ)| ^ Module.finrank ℚ F)⁻¹

theorem positive : 0 < constant F :=
  inv_pos.mpr (pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))) _)

variable {I J : Ideal (𝓞 F)} {z θ θ' : F}

/-- If z I consists of integers, its absolute norm is at least one.
Choose a nonzero denominator r in I. Then (r) divides (zr)I, so
taking norms and cancelling N(r) proves the claim. -/
theorem integral (hI : I ≠ ⊥) (hz : z ≠ 0)
    (h : ∀ x ∈ I, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = z * algebraMap (𝓞 F) F x) :
    1 ≤ (∏ v : InfinitePlace F, ‖v.embedding z‖^v.mult) * (Ideal.absNorm I : ℝ) := by
  obtain ⟨r,hr,hr0⟩ := (Submodule.ne_bot_iff I).mp hI
  obtain ⟨a,ha⟩ := h r hr
  have hr' : algebraMap (𝓞 F) F r ≠ 0 :=
    (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hr0
  have ha0 : a ≠ 0 := by
    intro he
    exact mul_ne_zero hz hr' (ha.symm.trans (by rw [he,map_zero]))
  have hle : Ideal.span {a} * I ≤ Ideal.span {r} := by
    apply Ideal.span_singleton_mul_le_iff.mpr
    intro x hx
    obtain ⟨b,hb⟩ := h x hx
    refine Ideal.mem_span_singleton.mpr ⟨b,?_⟩
    apply (show Function.Injective (algebraMap (𝓞 F) F) from RingOfIntegers.coe_injective)
    rw [map_mul,map_mul,ha,hb]
    ring
  have hp : Ideal.span {a} * I ≠ ⊥ :=
    mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp ha0) hI
  have hn := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp))
    (Ideal.absNorm_dvd_absNorm_of_le hle)
  have hb : (Ideal.absNorm (Ideal.span {r}) : ℝ) ≤
      (Ideal.absNorm (Ideal.span {a} * I) : ℝ) := Nat.cast_le.mpr hn
  have hrn : 0 < (Ideal.absNorm (Ideal.span {r}) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
      (mt Ideal.span_singleton_eq_bot.mp hr0)))
  rw [map_mul,Nat.cast_mul,IdealPacking.norm_eq a] at hb
  simp only [ha,map_mul,norm_mul,mul_pow,prod_mul_distrib] at hb
  rw [← IdealPacking.norm_eq r] at hb
  apply le_of_mul_le_mul_left _ hrn
  rw [mul_one]
  exact hb.trans_eq (by ring)

theorem dual (hI : I ≠ ⊥) (hz : z ≠ 0)
    (h : ∀ x ∈ I, algebraMap (𝓞 F) F x * z ∈ SlopeCount.dual F) :
    constant F ≤ (∏ v : InfinitePlace F, ‖v.embedding z‖^v.mult) * (Ideal.absNorm I : ℝ) := by
  have hd : (discr F : F) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero F)
  have hi : ∀ x ∈ I, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a =
      ((discr F : F) * z) * algebraMap (𝓞 F) F x := by
    intro x hx
    obtain ⟨a,ha⟩ := SlopeCount.clear F (h x hx)
    exact ⟨a,ha.trans (by ring)⟩
  have hb := integral F hI (mul_ne_zero hd hz) hi
  simp only [map_mul,map_intCast,norm_mul,Complex.norm_intCast,mul_pow,
    prod_mul_distrib,prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq] at hb
  have hpos : 0 < |(discr F : ℝ)|^Module.finrank ℚ F :=
    pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))) _
  rw [constant, ← one_div, div_le_iff₀ hpos]
  exact hb.trans_eq (by ring)

theorem bound (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hθ : I ≤ conductor (TraceCenter.center F θ))
    (hθ' : J ≤ conductor (TraceCenter.center F θ')) (hne : θ ≠ θ') :
    constant F ≤ (∏ v : InfinitePlace F, ‖v.embedding θ - v.embedding θ'‖^v.mult) *
      (Ideal.absNorm (I ⊓ J) : ℝ) := by
  have hk : I ⊓ J ≠ ⊥ :=
    ne_bot_of_le_ne_bot (show I * J ≠ ⊥ from mul_ne_zero hI hJ) Ideal.mul_le_inf
  simp only [← map_sub]
  apply dual F hk (sub_ne_zero.mpr hne)
  intro x hx
  rw [mul_sub]
  exact (SlopeCount.dual F).sub_mem ((TraceCenter.mem F θ x).mp (hθ hx.1))
    ((TraceCenter.mem F θ' x).mp (hθ' hx.2))

theorem ratio (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hθ : I ≤ conductor (TraceCenter.center F θ))
    (hθ' : J ≤ conductor (TraceCenter.center F θ')) (hne : θ ≠ θ') :
    constant F ≤ (∏ v : InfinitePlace F, ‖v.embedding θ - v.embedding θ'‖^v.mult) *
      ((Ideal.absNorm I : ℝ) * Ideal.absNorm J / Ideal.absNorm (I ⊔ J)) := by
  have hp : (Ideal.absNorm (I ⊔ J) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (mt Ideal.absNorm_eq_zero_iff.mp (ne_bot_of_le_ne_bot hI le_sup_left))
  have he : (Ideal.absNorm (I ⊓ J) : ℝ) =
      (Ideal.absNorm I : ℝ) * Ideal.absNorm J / Ideal.absNorm (I ⊔ J) := by
    rw [eq_div_iff hp, mul_comm, ← Nat.cast_mul, ← Nat.cast_mul,
      ← map_mul, ← map_mul, Ideal.sup_mul_inf]
  rw [← he]
  exact bound F hI hJ hθ hθ' hne

end TraceSeparation
#print axioms TraceSeparation.positive
#print axioms TraceSeparation.integral
#print axioms TraceSeparation.dual
#print axioms TraceSeparation.bound
#print axioms TraceSeparation.ratio
