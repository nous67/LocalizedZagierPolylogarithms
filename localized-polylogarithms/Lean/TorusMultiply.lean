import TorusExact

/-!
# Integral multiplication on the coordinate torus

The transpose of the integral multiplication matrix acts on the dual
torus. Its kernel consists of the frequencies with conductor dividing
the multiplier ideal. Divisibility of the circle gives surjectivity
for every nonzero multiplier.
-/

noncomputable section
open NumberField WeightFive.FourierCount TorusCharacter TorusExact Finset MeasureTheory
open scoped Classical

namespace TorusMultiply
variable {F : Type} [Field F] [NumberField F]

/-- The additive map used to transport arcs. Row i records the integral
coordinates of the product of a with the i-th basis element. -/
def multiply (a : 𝓞 F) : UnitAddTorus (Axis F) →+ UnitAddTorus (Axis F) where
  toFun θ i := ∑ j, coords F (a * RingOfIntegers.basis F i) j • θ j
  map_zero' := by ext i; simp
  map_add' := by intro θ τ; ext i; simp [smul_add, sum_add_distrib]

theorem apply (a : 𝓞 F) (θ : UnitAddTorus (Axis F)) (i : Axis F) :
    multiply a θ i = ∑ j, coords F (a * RingOfIntegers.basis F i) j • θ j := rfl

theorem continuous (a : 𝓞 F) : Continuous (multiply a) := by
  refine continuous_pi fun i => ?_
  simp only [apply]
  exact continuous_finset_sum _ fun j _ => (continuous_apply j).const_smul _

/-- The same map bundled with continuity. -/
def endomorphism (a : 𝓞 F) :
    ContinuousAddMonoidHom (UnitAddTorus (Axis F)) (UnitAddTorus (Axis F)) where
  toAddMonoidHom := multiply a
  continuous_toFun := continuous a

private theorem evaluate (n : Axis F → ℤ) (θ : UnitAddTorus (Axis F)) :
    (AddCircle.toCircle (∑ j, n j • θ j) : ℂ) = UnitAddTorus.mFourier n θ := by
  suffices ∀ s : Finset (Axis F), (AddCircle.toCircle (∑ j ∈ s, n j • θ j) : ℂ) =
      ∏ j ∈ s, fourier (n j) (θ j) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj,prod_insert hj,AddCircle.toCircle_add,Circle.coe_mul,ih,fourier_apply]

/-- Multiplication is adjoint to multiplication of the lattice argument. -/
theorem phase_multiply (a x : 𝓞 F) (θ : UnitAddTorus (Axis F)) :
    phase (coords F) x (multiply a θ) = phase (coords F) (a*x) θ := by
  let b := RingOfIntegers.basis F
  let P (u : 𝓞 F) := phase (coords F) u (multiply a θ) = phase (coords F) (a*u) θ
  have hb (i : Axis F) : P (b i) := by
    unfold P b
    rw [phase_basis,apply]
    exact evaluate _ _
  have hz (n : ℤ) (i : Axis F) : P (n • b i) := by
    have hn (k : ℕ) : P (k • b i) := by
      unfold P
      rw [mul_smul_comm,phase_nat,phase_nat,hb i]
    cases n with
    | ofNat k => simpa using hn k
    | negSucc k =>
      rw [Int.negSucc_eq, neg_smul, ← Nat.cast_succ, natCast_zsmul]
      unfold P
      rw [mul_neg,phase_neg,phase_neg,hn (k+1)]
  change P x
  rw [← b.sum_repr x]
  refine Finset.sum_induction _ P ?_ ?_ ?_
  · intro u v hu hv
    unfold P at *
    rw [mul_add,phase_add,phase_add,hu,hv]
  · simp [P,phase_zero]
  · exact fun i _ => hz _ i

/-- Characters of the lattice distinguish points of the torus. -/
theorem phase_right_injective (F : Type) [Field F] [NumberField F] :
    Function.Injective (fun θ : UnitAddTorus (Axis F) => fun x => phase (coords F) x θ) :=
  fun _ _ h => phase_ext (congrFun h)

/-- Torus points also distinguish any two different lattice elements. -/
theorem phase_left_injective (F : Type) [Field F] [NumberField F] :
    Function.Injective (phase (coords F)) := by
  intro x y h
  by_contra hxy
  have h1 (θ : UnitAddTorus (Axis F)) : phase (coords F) (x-y) θ = 1 := by
    have hne : phase (coords F) y θ ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_unit]; norm_num)
    apply mul_right_cancel₀ hne
    rw [← phase_add, sub_add_cancel, one_mul, h]
  have hor := phase_orthogonal (coords F) (coords_injective F) (x-y)
  simp [h1, sub_ne_zero.mpr hxy] at hor

theorem multiply_injective (F : Type) [Field F] [NumberField F] :
    Function.Injective (multiply (F := F)) := by
  intro a b h
  apply phase_left_injective F
  funext θ
  simpa only [phase_multiply,mul_one] using
    congrArg (fun f : UnitAddTorus (Axis F) →+ UnitAddTorus (Axis F) =>
      phase (coords F) 1 (f θ)) h

theorem multiply_mul (a b : 𝓞 F) (θ : UnitAddTorus (Axis F)) :
    multiply (a*b) θ = multiply a (multiply b θ) := by
  apply phase_ext
  intro x
  rw [phase_multiply,phase_multiply,phase_multiply,mul_comm a b,mul_assoc]

theorem multiply_natCast (n : ℕ) (θ : UnitAddTorus (Axis F)) :
    multiply (n : 𝓞 F) θ = n • θ := by
  apply phase_ext
  intro x
  rw [phase_multiply,phase_nsmul,nsmul_eq_mul]

/-- The kernel criterion includes the zero multiplier. -/
theorem mem_ker (a : 𝓞 F) (θ : UnitAddTorus (Axis F)) :
    θ ∈ (multiply a).ker ↔ Ideal.span {a} ≤ conductor θ := by
  rw [AddMonoidHom.mem_ker, Ideal.span_singleton_le_iff_mem, mem_conductor]
  simp_rw [← phase_multiply]
  constructor
  · intro he x
    rw [he]
    simp [phase,UnitAddTorus.mFourier]
  · intro h
    exact phase_ext fun x => (h x).trans (by simp [phase,UnitAddTorus.mFourier])

def kernelEquiv (a : 𝓞 F) :
    (multiply a).ker ≃ {θ : UnitAddTorus (Axis F) // Ideal.span {a} ≤ conductor θ} :=
  Equiv.subtypeEquivRight (mem_ker a)

theorem kernel_card {a : 𝓞 F} (ha : a ≠ 0) :
    Nat.card (multiply a).ker = Ideal.absNorm (Ideal.span {a}) :=
  (Nat.card_congr (kernelEquiv a)).trans (level_card (mt Ideal.span_singleton_eq_bot.mp ha))

theorem kernel_norm {a : 𝓞 F} (ha : a ≠ 0) :
    Nat.card (multiply a).ker = (Algebra.norm ℤ a).natAbs :=
  (kernel_card ha).trans (Ideal.absNorm_span_singleton a)

theorem kernel_finite {a : 𝓞 F} (ha : a ≠ 0) : Finite (multiply a).ker := by
  have hn : Ideal.absNorm (Ideal.span {a}) ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha)
  exact Nat.finite_of_card_ne_zero (by rw [kernel_card ha]; exact hn)

/-- A nonzero principal ideal contains its positive absolute norm n.
Factor n = a*b and first divide in every circle by n. -/
theorem surjective {a : 𝓞 F} (ha : a ≠ 0) : Function.Surjective (multiply a) := by
  let n := Ideal.absNorm (Ideal.span {a})
  have hn : n ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha)
  have hm : (n : 𝓞 F) ∈ Ideal.span {a} := Ideal.absNorm_mem _
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hm
  intro θ
  let τ : UnitAddTorus (Axis F) := fun i => DivisibleBy.div (θ i) (n : ℤ)
  refine ⟨multiply b τ, ?_⟩
  rw [← multiply_mul, ← hb, multiply_natCast]
  funext i
  change n • τ i = θ i
  rw [← natCast_zsmul]
  exact DivisibleBy.div_cancel (θ i) (Int.natCast_ne_zero.mpr hn)

/-- Every target has the full number of preimages, including targets
outside the torsion subgroup. -/
theorem fiber_card {a : 𝓞 F} (ha : a ≠ 0) (θ : UnitAddTorus (Axis F)) :
    Nat.card {τ : UnitAddTorus (Axis F) // multiply a τ = θ} = (Algebra.norm ℤ a).natAbs :=
  (Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective (surjective ha) θ)).trans
    (kernel_norm ha)

/-- The precise change in the ideal conductor under the torus action. -/
theorem conductor_multiply (a : 𝓞 F) (θ : UnitAddTorus (Axis F)) :
    conductor (multiply a θ) = (conductor θ).colon (Ideal.span {a}) := by
  ext x
  rw [mem_conductor, Ideal.mem_colon_singleton, mul_comm x a, mem_conductor]
  simp_rw [phase_multiply,mul_assoc]

theorem factor (a : 𝓞 F) {θ : UnitAddTorus (Axis F)} (hθ : conductor θ ≠ ⊥) :
    conductor θ = (conductor θ ⊔ Ideal.span {a}) * conductor (multiply a θ) := by
  rw [conductor_multiply]
  exact ConductorImage.factor a hθ

theorem multiply_center {q r : Ideal (𝓞 F)} (a : 𝓞 F) (h : q = (q ⊔ Ideal.span {a}) * r)
    (hq : q ≠ ⊥) (hr : r ≠ ⊥) (χ : AddChar (𝓞 F ⧸ q) ℂ) :
    multiply a (center hq χ) = center hr (ConductorImage.descend a h χ) := by
  apply phase_ext
  intro x
  rw [phase_multiply,phase_center,phase_center,ConductorImage.descend_apply]

/-- Operator norm bound in the product circle metric from the row sums
of the integral multiplication matrix. -/
theorem norm_bound (a : 𝓞 F) {K : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ i, (∑ j, ‖coords F (a * RingOfIntegers.basis F i) j‖) ≤ K)
    (θ : UnitAddTorus (Axis F)) : ‖multiply a θ‖ ≤ K * ‖θ‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))).mpr fun i => ?_
  rw [apply]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (hrow i) (norm_nonneg θ)))
  rw [sum_mul]
  exact sum_le_sum fun j _ => (norm_zsmul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm θ j) (norm_nonneg _))

section Haar
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The transport preserves the probability used in the Fourier count. -/
theorem measure_preserving {a : 𝓞 F} (ha : a ≠ 0) :
    MeasurePreserving (multiply a) (prob (Axis F)) (prob (Axis F)) := by
  unfold prob
  exact AddMonoidHom.measurePreserving (continuous a) (surjective ha) rfl

end Haar
end TorusMultiply
#print axioms TorusMultiply.continuous
#print axioms TorusMultiply.endomorphism
#print axioms TorusMultiply.phase_multiply
#print axioms TorusMultiply.phase_right_injective
#print axioms TorusMultiply.phase_left_injective
#print axioms TorusMultiply.multiply_injective
#print axioms TorusMultiply.multiply_mul
#print axioms TorusMultiply.multiply_natCast
#print axioms TorusMultiply.mem_ker
#print axioms TorusMultiply.kernelEquiv
#print axioms TorusMultiply.kernel_card
#print axioms TorusMultiply.kernel_norm
#print axioms TorusMultiply.kernel_finite
#print axioms TorusMultiply.surjective
#print axioms TorusMultiply.fiber_card
#print axioms TorusMultiply.conductor_multiply
#print axioms TorusMultiply.factor
#print axioms TorusMultiply.multiply_center
#print axioms TorusMultiply.norm_bound
#print axioms TorusMultiply.measure_preserving
