import Mathlib

/-!
# A kernel certificate in dimension at most six

The two triangular coordinate tests use different maps. The last coordinates
of the first two range witnesses need not be specified.
-/

namespace BinaryFive

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Independence of the kernel candidates follows from three probes. -/
theorem probe_independent (P : V →ₗ[ℚ] (Fin 3 → ℚ)) (v₁ v₂ v₃ : V)
    (p₁ : P v₁ = ![-1, 0, 0]) (p₂ : P v₂ = ![0, 1, 0]) (p₃ : P v₃ = ![1, -1, -1]) :
    LinearIndependent ℚ ![v₁, v₂, v₃] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_three] at hc
  change c 0 • v₁ + c 1 • v₂ + c 2 • v₃ = 0 at hc
  have h := congrArg P hc
  simp only [map_add, map_smul, map_zero, p₁, p₂, p₃] at h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp at h₀ h₁ h₂
  fin_cases i <;> simp <;> linarith

/-- The third witness corrects the two unspecified coordinates. -/
theorem witness_surjective (f : V →ₗ[ℚ] (Fin 3 → ℚ)) (u₁ u₂ u₃ : V)
    (a₁ : f u₁ 0 = 1) (b₁ : f u₁ 1 = 0)
    (a₂ : f u₂ 0 = 0) (b₂ : f u₂ 1 = 1) (h₃ : f u₃ = ![0, 0, 1]) :
    Function.Surjective f := by
  intro y
  refine ⟨y 0 • u₁ + y 1 • u₂ + (y 2 - y 0 * f u₁ 2 - y 1 * f u₂ 2) • u₃, ?_⟩
  funext i
  fin_cases i <;> simp [a₁, b₁, a₂, b₂, h₃]

/-- The probe and range certificates exhaust the kernel under the dimension bound. -/
theorem kernel_eq_span [FiniteDimensional ℚ V] (hd : Module.finrank ℚ V ≤ 6)
    (f P : V →ₗ[ℚ] (Fin 3 → ℚ)) (v₁ v₂ v₃ u₁ u₂ u₃ : V)
    (k₁ : v₁ ∈ LinearMap.ker f) (k₂ : v₂ ∈ LinearMap.ker f) (k₃ : v₃ ∈ LinearMap.ker f)
    (p₁ : P v₁ = ![-1, 0, 0]) (p₂ : P v₂ = ![0, 1, 0]) (p₃ : P v₃ = ![1, -1, -1])
    (a₁ : f u₁ 0 = 1) (b₁ : f u₁ 1 = 0)
    (a₂ : f u₂ 0 = 0) (b₂ : f u₂ 1 = 1) (h₃ : f u₃ = ![0, 0, 1]) :
    LinearMap.ker f = Submodule.span ℚ {v₁, v₂, v₃} := by
  have hs := finrank_span_eq_card (probe_independent P v₁ v₂ v₃ p₁ p₂ p₃)
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union, Fintype.card_fin] at hs
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (witness_surjective f u₁ u₂ u₃ a₁ b₁ a₂ b₂ h₃),
    finrank_top, Module.finrank_pi, Fintype.card_fin] at hr
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact k₁
    · exact k₂
    · exact k₃
  · omega

end BinaryFive

#print axioms BinaryFive.kernel_eq_span
