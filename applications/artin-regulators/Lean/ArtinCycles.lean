import ArtinCommon
import SimultaneousCycles

/-! Combining the two routes to a common input. In the low weights
the representatives need no common support condition. The arbitrary
range uses the pure-period spanning input of arithmetic localization. -/
open TensorProduct
noncomputable section
namespace ArtinRegulators
variable {G : Type} [Group G] [Fintype G]

/-- One weight. B denotes its rational symbol quotient. A cycle is
an element with zero boundary. The regulator image of the projected
regular generator is supplied by the equivariant comparison. -/
structure Weight (G B : Type) [Group G] [AddCommGroup B] [Module ℚ B] (n : ℕ) where
  o : Orbit G
  D : Type
  [dadd : AddCommGroup D]
  [dmod : Module ℚ D]
  d : B →ₗ[ℚ] D
  V : Type
  [vadd : AddCommGroup V]
  [vmod : Module ℚ V]
  ψ : LinearMap.ker d →ₗ[ℚ] V
  onto : Function.Surjective ψ
  reg : V →ₗ[ℚ] (G → ℂ)
  period : B → G → ℂ
  compare : ∀ z : LinearMap.ker d, reg (ψ z) = ((n-1).factorial : ℚ) • period z.val
  generator : ∃ v, reg v = o.period

attribute [instance] Weight.dadd Weight.dmod Weight.vadd Weight.vmod

variable {B : Type} [AddCommGroup B] [Module ℚ B] {n : ℕ}

def Weight.Good (a : Weight G B n) (x : B) :=
  a.d x = 0 ∧ Realizes a.o (a.period x)

theorem Weight.lift (a : Weight G B n) : ∃ x, a.Good x := by
  obtain ⟨v,hv⟩ := a.generator
  obtain ⟨z,hz⟩ := a.onto (((n-1).factorial : ℚ) • v)
  have e := a.compare z
  rw [hz,map_smul,hv] at e
  have h : a.o.period = a.period z.val :=
    smul_right_injective (G → ℂ) (by positivity : ((n-1).factorial : ℚ) ≠ 0) e
  refine ⟨z.val,z.property,?_⟩
  rw [← h]
  exact a.o.realizes

/-- Theorem 1.1 through the simultaneous block identities. Any
arithmetic evaluation of the multiplicity determinants can then be
substituted for the same three choices of coefficients. -/
theorem three_weights {S U V W : Type} [AddCommGroup S] [Module ℚ S]
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (L : Symbols S U V W)
    (a : Weight G U 2) (b : Weight G V 3) (c : Weight G W 4) :
    ∃ x : S, a.Good (L.two x) ∧ b.Good (L.three x) ∧ c.Good (L.four x) := by
  obtain ⟨u,hu⟩ := a.lift
  obtain ⟨v,hv⟩ := b.lift
  obtain ⟨w,hw⟩ := c.lift
  obtain ⟨x,h₁,h₂,h₃⟩ := L.simultaneous u v w
  exact ⟨x,by rw [h₁,h₂,h₃]; exact ⟨hu,hv,hw⟩⟩

/-- Corollary 3.2 with the common-support surjectivity step expanded.
D encodes the boundary in all weights. J indexes those weights. -/
theorem localized_orbits {J S D W P A : Type} {V : J → Type}
    [AddCommGroup S] [Module ℚ S] [AddCommGroup D] [Module ℚ D]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup P] [Module ℝ P]
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℚ (V j)]
    (d : S →ₗ[ℚ] D) (ψ : LinearMap.ker d →ₗ[ℚ] (∀ j, V j))
    (b : (ℝ ⊗[ℚ] D) →ₗ[ℝ] W) (hb : Function.Injective b)
    (period : (ℝ ⊗[ℚ] S) →ₗ[ℝ] P) (reg : (ℝ ⊗[ℚ] (∀ j, V j)) →ₗ[ℝ] P)
    (hr : Function.Injective reg)
    (hcompare : ∀ x : LinearMap.ker d, period ((1:ℝ) ⊗ₜ[ℚ] x.val) =
      reg ((1:ℝ) ⊗ₜ[ℚ] ψ x))
    (u : A → S)
    (span : ∀ p : P, ((0:W),p) ∈ Submodule.span ℝ
      (Set.range fun a => (b ((1:ℝ) ⊗ₜ[ℚ] d (u a)), period ((1:ℝ) ⊗ₜ[ℚ] u a))))
    (o : J → Orbit G) (r : ∀ j, V j →ₗ[ℚ] (G → ℂ))
    (t : ∀ j, V j) (ht : ∀ j, r j (t j) = (o j).period)
    (n : J → ℕ) (eval : J → LinearMap.ker d → G → ℂ)
    (compare : ∀ j x, r j (ψ x j) = ((n j-1).factorial : ℚ) • eval j x) :
    ∃ x : LinearMap.ker d, ∀ j, Realizes (o j) (eval j x) :=
  common_orbit o ψ (ArithmeticLocalization.simultaneous d ψ b hb period reg hr hcompare u span)
    r t ht (fun j => n j - 1) eval compare

end ArtinRegulators
#print axioms ArtinRegulators.three_weights
#print axioms ArtinRegulators.localized_orbits
