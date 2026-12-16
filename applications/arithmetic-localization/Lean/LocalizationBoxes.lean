import LocalizationCriterion

/-! Interpolate independently in every parameter. First remove the three
balancing exponents, then free the exponents on the primes and units.
The padding grid may vary with every unpadded choice. -/
noncomputable section
open scoped Classical
namespace ArithmeticLocalization
variable {ι σ : Type} {n : ℕ} {S : Set (σ → ℝ)}

theorem Reach.box [Fintype ι] (a : σ → ℝ) (E : (ι → ℝ) →ₗ[ℝ] (σ → ℝ))
    (T : ι → Finset ℝ) (ht : ∀ i, n < (T i).card)
    (h : ∀ u, (∀ i, u i ∈ T i) → Reach n S (a + E u)) (u : ι → ℝ) :
    Reach n S (a + E u) := by
  suffices ∀ U : Finset ι, ∀ x : ι → ℝ, (∀ i ∉ U, x i ∈ T i) → Reach n S (a + E x) from
    this Finset.univ u (by simp)
  intro U
  induction U using Finset.induction_on with
  | empty => simpa using h
  | @insert i U _hi ih =>
    intro x hx
    have hu (r : ℝ) : a + E (Function.update x i r) =
        line (a + E (Function.update x i 0)) (E (Pi.single i 1)) r := by
      have he : Function.update x i r = Function.update x i 0 + r • (Pi.single i 1 : ι → ℝ) := by
        funext j
        by_cases e : j = i
        · subst j; simp
        · simp [Function.update_of_ne e,Pi.single_eq_of_ne e]
      rw [he,map_add,map_smul,← add_assoc]
      rfl
    have hh := Reach.extrapolate (n := n) (S := S) (a + E (Function.update x i 0))
      (E (Pi.single i 1)) (T i) (ht i) (fun r hr => by
        rw [← hu]
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j; simpa using hr
        · rw [Function.update_of_ne e]
          exact hx j (by simp [e,hj])) (x i)
    rw [← hu,Function.update_eq_self] at hh
    exact hh

/-- For each choice of the original parameters the three padding
directions and all of their nodes can be chosen afresh. -/
def Padded (n : ℕ) (S : Set (σ → ℝ)) (a : σ → ℝ)
    (E : (ι → ℝ) →ₗ[ℝ] (σ → ℝ)) : Prop :=
  ∃ T : ι → Finset ℝ, (∀ i, n < (T i).card) ∧
    ∀ u, (∀ i, u i ∈ T i) →
      ∃ (L : (Fin 3 → ℝ) →ₗ[ℝ] (σ → ℝ)) (R : Fin 3 → Finset ℝ), (∀ i, n < (R i).card) ∧
        ∀ v, (∀ i, v i ∈ R i) → a + E u + L v ∈ S

theorem Padded.reach [Fintype ι] {a : σ → ℝ} {E : (ι → ℝ) →ₗ[ℝ] (σ → ℝ)}
    (h : Padded n S a E) (u) : Reach n S (a + E u) := by
  obtain ⟨T,ht,h⟩ := h
  refine Reach.box a E T ht (fun w hw => ?_) u
  obtain ⟨L,R,hr,hR⟩ := h w hw
  simpa using Reach.box (n := n) (S := S) (a + E w) L R hr
    (fun v hv => Reach.seed _ (hR v hv)) 0

end ArithmeticLocalization
#print axioms ArithmeticLocalization.Reach.box
#print axioms ArithmeticLocalization.Padded.reach
