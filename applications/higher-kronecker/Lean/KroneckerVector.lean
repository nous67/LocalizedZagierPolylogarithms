import HigherKronecker
import Mathlib.FieldTheory.Galois.Basic
/-!
The finite descent in §2. Separate equivariance of the character
ratios from the analytic theorem asserting it. The index g labels
translates of a rational generator. B is the inverse character table,
including the group-order denominator.
-/
noncomputable section
open scoped Classical
open Module NumberField PeriodCriterion BBDR.Published
namespace HigherKronecker
variable {G J K V : Type} [Fintype G] [Fintype J]
  [Field K] [Algebra ℚ K] [IsGalois ℚ K] [FiniteDimensional ℚ K]
  [AddCommGroup V] [Module ℚ V]

omit [Fintype G] in
/-- Descent takes place in a finite Galois field of definition. -/
theorem rational_coefficients (B : G → J → K) (u : J → K)
    (equiv : ∀ τ : K ≃ₐ[ℚ] K, ∃ e : Equiv.Perm J,
      (∀ g j, τ (B g j) = B g (e j)) ∧ ∀ j, τ (u j) = u (e j)) :
    ∃ q : G → ℚ, ∀ g, algebraMap ℚ K (q g) = ∑ j, B g j * u j := by
  have h (g : G) : (∑ j, B g j * u j) ∈ Set.range (algebraMap ℚ K) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) _).mpr
    intro τ
    obtain ⟨e,hb,hu⟩ := equiv τ
    simp only [map_sum,map_mul,hb,hu]
    exact Equiv.sum_comp e (fun j => B g j * u j)
  exact Classical.axiomOfChoice h

/-- The regulator of the g-th translate has Fourier component
C(j,g) times that of the generator. Inversion plus rationality then
gives one rational vector realizing all prescribed components. -/
theorem descent (ι : K →ₐ[ℚ] ℂ) (C : J → G → K) (B : G → J → K)
    (inv : ∀ j k, ∑ g, C j g * B g k = if j = k then 1 else 0)
    (u : J → K) (equiv : ∀ τ : K ≃ₐ[ℚ] K, ∃ e : Equiv.Perm J,
      (∀ g j, τ (B g j) = B g (e j)) ∧ ∀ j, τ (u j) = u (e j))
    (t : G → V) (L : J → V →ₗ[ℚ] ℂ) (v d : J → ℂ)
    (translate : ∀ j g, L j (t g) = ι (C j g) * v j)
    (ratio : ∀ j, d j = ι (u j) * v j) :
    ∃ κ : V, ∀ j, L j κ = d j := by
  obtain ⟨q,hq⟩ := rational_coefficients B u equiv
  have recover (j : J) : ∑ g, C j g * algebraMap ℚ K (q g) = u j := by
    simp only [hq,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc,← Finset.sum_mul,inv]
    simp [ite_mul]
  refine ⟨∑ g, q g • t g,fun j => ?_⟩
  rw [map_sum,ratio,← recover]
  simp only [map_sum,map_mul,AlgHom.commutes,map_smul,translate,Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Rat.cast_smul_eq_qsmul ℂ,smul_eq_mul]
  simp [mul_left_comm,mul_assoc]

/-- Obtain the special vector at all embeddings from transformed
derivative values, with explicit Fourier injectivity and translation.
The Gross/Deninger input is the equivariant ratio tuple. -/
theorem vector_of_ratios {H : Type} [Field H] [NumberField H] {i : ℕ}
    (σ : G → (H →+* ℂ)) (r : V →ₗ[ℚ] target H i) (deriv : G → ℝ)
    (ι : K →ₐ[ℚ] ℂ) (C : J → G → K) (B : G → J → K)
    (inv : ∀ j k, ∑ g, C j g * B g k = if j = k then 1 else 0)
    (u : J → K) (equiv : ∀ τ : K ≃ₐ[ℚ] K, ∃ e : Equiv.Perm J,
      (∀ g j, τ (B g j) = B g (e j)) ∧ ∀ j, τ (u j) = u (e j))
    (t : G → V) (v : J → ℂ)
    (fourier : (G → ℝ) →ₗ[ℚ] (J → ℂ)) (inj : Function.Injective fourier)
    (translate : ∀ j g, fourier (fun a =>
      sign i / (2*Real.pi)^(i+1) * axis H i (σ a) (r (t g))) j = ι (C j g) * v j)
    (ratio : ∀ j, fourier deriv j = ι (u j) * v j) :
    SpecialVector σ r deriv := by
  let regulator : V →ₗ[ℚ] (G → ℝ) := LinearMap.pi fun a =>
    (sign i / (2*Real.pi)^(i+1)) • (axis H i (σ a)).comp r
  let L : J → V →ₗ[ℚ] ℂ := fun j => (LinearMap.proj j).comp (fourier.comp regulator)
  obtain ⟨κ,hκ⟩ := descent ι C B inv u equiv t L v (fourier deriv) translate ratio
  have e : regulator κ = deriv := inj (funext hκ)
  exact ⟨κ,fun a => (congrFun e a).symm⟩

/-- End-to-end form of Theorem 1.1 with the arithmetic data left
explicit. There is no assumption that some partial-zeta vector is
already the regulator of a rational cycle. -/
theorem ordinary_of_ratios {H : Type} [Field H] [NumberField H] {i : ℕ}
    (F : ℕ → Type) [∀ n, AddCommGroup (F n)] [∀ n, Module ℚ (F n)]
    (ρ : ∀ j, F (j+2) →ₗ[ℚ] target H j)
    (ψ : ∀ j, NativeQuot H standard j →+ F (j+2))
    (hb : ∀ j, BBDR.Published.Borel H j (ρ j))
    (hg : ∀ j, Diagram H standard j (ρ j) (ψ j))
    (σ : G → (H →+* ℂ)) (D : ℝ) (deriv zeta : G → ℝ)
    (ι : K →ₐ[ℚ] ℂ) (C : J → G → K) (B : G → J → K)
    (inv : ∀ j k, ∑ g, C j g * B g k = if j = k then 1 else 0)
    (u : J → K) (equiv : ∀ τ : K ≃ₐ[ℚ] K, ∃ e : Equiv.Perm J,
      (∀ g j, τ (B g j) = B g (e j)) ∧ ∀ j, τ (u j) = u (e j))
    (t : G → F (i+2)) (v : J → ℂ)
    (fourier : (G → ℝ) →ₗ[ℚ] (J → ℂ)) (inj : Function.Injective fourier)
    (translate : ∀ j g, fourier (fun a =>
      sign i / (2*Real.pi)^(i+1) * axis H i (σ a) (ρ i (t g))) j = ι (C j g) * v j)
    (ratio : ∀ j, fourier deriv j = ι (u j) * v j)
    (hf : ∀ a, zeta a = (-1:ℝ)^(i+1) * (2*Real.pi)^(2*(i+2)-1) *
      D ^ ((1:ℝ)/2 - (i+2:ℕ)) / ((i+1).factorial : ℝ)^2 * deriv a)
    {η : ℝ} (hη : 0 < η) :
    ∃ w : SumCycle H i η, ∀ a,
      zeta a = 2 * sign i * (2*Real.pi)^(i+2) / ((i+1).factorial : ℝ) *
        D ^ ((1:ℝ)/2 - (i+2:ℕ)) * periodAt w (σ a) :=
  from_zagier F ρ ψ hb hg σ D deriv zeta
    (vector_of_ratios σ (ρ i) deriv ι C B inv u equiv t v fourier inj translate ratio) hf hη

end HigherKronecker
#print axioms HigherKronecker.rational_coefficients
#print axioms HigherKronecker.vector_of_ratios
#print axioms HigherKronecker.ordinary_of_ratios
