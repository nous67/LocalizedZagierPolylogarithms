import DisplacedPhase
import ArcTest

/-!
# Displaced additive sums as admissible free blocks

Tail tests are indexed by position, so repeated labels are allowed.
The resulting wave is the sum over the actual support of each label,
including in the case of an empty tail. No choice of a real lift of
the finite additive character is needed.
-/
noncomputable section
open NumberField Finset Filter Real
open NumberField.mixedEmbedding (mixedSpace)
open scoped Classical
namespace PhaseBlock
open DisplacedPhase GluingScreen
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [NumberField F] {C : Type*} [Fintype C] {k : ℕ}
  (S : C → Finset (𝓞 F)) (H : ℝ) (s : ℕ) (a : 𝓞 F)
  (β : mixedSpace F →L[ℝ] ℝ) (i : C) (j : Fin k → C)
  (ψ : mixedSpace F → ℂ) (φ : Fin k → mixedSpace F → ℂ)

def tail (y : Fin k → ↥(sites S)) : mixedSpace F :=
  (H^s)⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F a) * ∏ r, point H (y r).val

theorem tail_bound {A : ℝ} (ha : ‖(H^s)⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F a)‖ ≤ A)
    (hS : ∀ l, ∀ x ∈ S l, ‖point H x‖ ≤ A) (y : Fin k → ↥(sites S)) :
    ‖tail S H s a y‖ ≤ A * A^k := by
  have h : ∀ r ∈ (univ : Finset (Fin k)), ‖point H (y r).val‖ ≤ A := by
    intro r _
    obtain ⟨l,_,hx⟩ := mem_biUnion.mp (y r).property
    exact hS l _ hx
  have hp := mixed_prod (z := fun r => point H (y r).val) univ h
  rw [card_univ, Fintype.card_fin] at hp
  exact (mixed_mul _ _).trans (mul_le_mul ha hp (norm_nonneg _) ((norm_nonneg _).trans ha))

def block : ArcTest.Block S k where
  i := i
  j := j
  Z := weight H β (fun x => ψ (point H x.val))
    (fun y => ∏ r, φ r (point H (y r).val)) (tail S H s a)

variable (w : C → 𝓞 F → ℝ) (q : Ideal (𝓞 F)) (χ : AddChar (𝓞 F ⧸ q) ℂ)

/-- Exact arithmetic sum. Each variable uses its own alphabet and its own
weight, and the archimedean phase is applied to the full unscaled product. -/
def displaced : ℂ :=
  ∑ x : ↥(S i), ∑ y : (r : Fin k) → ↥(S (j r)),
    let z := a * (x.val * ∏ r, (y r).val)
    (w i x.val : ℂ) * ((∏ r, w (j r) (y r).val : ℝ) : ℂ) *
      (ψ (point H x.val) * ∏ r, φ r (point H (y r).val)) *
      (χ (Ideal.Quotient.mk q z) * phase ((H ^ (s+k+1))⁻¹ • β)
        (mixedEmbedding F (algebraMap (𝓞 F) F z)))

theorem wave_eq :
    ArcTest.wave (block S H s a β i j ψ φ) w q a χ =
      displaced S H s a β i j ψ φ w q χ := by
  let e : ((r : Fin k) → ↥(S (j r))) → (Fin k → ↥(sites S)) :=
    fun y r => ⟨(y r).val, mem_biUnion.mpr ⟨j r, mem_univ _, (y r).property⟩⟩
  have he : Function.Injective e := by
    intro y z h
    funext r
    exact Subtype.ext (congrArg (fun u : ↥(sites S) => u.val) (congrFun h r))
  unfold ArcTest.wave displaced
  simp only [block,weight,tail]
  symm
  refine sum_congr rfl fun x _ => Fintype.sum_of_injective e he _ _ ?_ ?_
  · intro y hy
    have hmiss : ∃ r, (y r).val ∉ S (j r) := by
      by_contra! hall
      exact hy ⟨fun r => ⟨(y r).val,hall r⟩, funext fun _ => Subtype.ext rfl⟩
    obtain ⟨r, hr⟩ := hmiss
    have hzero : ∏ l, extend S w (j l) (y l) = 0 :=
      prod_eq_zero (mem_univ r) (by simp only [extend, if_neg hr])
    rw [hzero, Complex.ofReal_zero, mul_zero, zero_mul, zero_mul]
  · intro y
    have hw (r : Fin k) : extend S w (j r) (e y r) = w (j r) (y r).val := by
      simp only [extend, e, if_pos (y r).property]
    have hs := translated_factor H 0 β s univ a x.val (fun r => (y r).val)
    have hz (z : mixedSpace F) : phase 0 z = 1 := by simp [phase]
    simp only [card_univ, Fintype.card_fin, zero_add, hz, one_mul] at hs
    simp only [hw, hs, e]
    ring

/-- The coefficient of the local unit average in the model is the same
displaced sum evaluated at the trivial finite character. -/
theorem mean_eq :
    ArcTest.mean (block S H s a β i j ψ φ) w =
      displaced S H s a β i j ψ φ w q 1 := by
  rw [← wave_eq]
  simp [ArcTest.mean, ArcTest.wave]

/-- One threshold works for every alphabet, every frozen coefficient,
every displacement and all test functions satisfying the stated bounds. -/
theorem admissible (F : Type) [Field F] [NumberField F] (C : Type*) [Fintype C]
    (k : ℕ) (A b : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ (S : C → Finset (𝓞 F)) (H : ℝ) (s : ℕ) (a : 𝓞 F)
      (β : mixedSpace F →L[ℝ] ℝ) (i : C) (j : Fin k → C)
      (ψ : mixedSpace F → ℂ) (φ : Fin k → mixedSpace F → ℂ) (T : Finset C),
      T.card ≤ k → i ∉ T → (∀ r, j r ∉ T) →
      ‖(H^s)⁻¹ • mixedEmbedding F (algebraMap (𝓞 F) F a)‖ ≤ A →
      (∀ l, ∀ x ∈ S l, ‖point H x‖ ≤ A) → ‖β‖ ≤ exp (b*t) →
      (∀ z, ‖ψ z‖ ≤ 1) → (∀ r z, ‖φ r z‖ ≤ 1) →
      (∀ z z', ‖ψ z - ψ z'‖ ≤ exp (b*t) * ‖z-z'‖) →
      ArcTest.Admissible (block S H s a β i j ψ φ) H (exp ((b+1)*t)) T := by
  filter_upwards [DisplacedPhase.eventual F (A * A^k) b]
    with t h S H s a β i j ψ φ T hT hi hj ha hS hβ hψ hφ hl
  refine ⟨hT,hi,hj,?_⟩
  apply h hβ (fun x => hψ (point H x.val)) _ (tail_bound S H s a ha hS)
    (fun x y => hl (point H x.val) (point H y.val))
  intro y
  rw [Complex.norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun r _ => hφ r _)

end PhaseBlock
#print axioms PhaseBlock.tail_bound
#print axioms PhaseBlock.wave_eq
#print axioms PhaseBlock.mean_eq
#print axioms PhaseBlock.admissible
