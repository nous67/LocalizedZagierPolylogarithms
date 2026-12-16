import WindowAllowable
import ArtinCommon

/-! Supply the simultaneous localization step of the one-orbit
determinant formula using the actual integral cycle kernels. -/
open Filter NumberField Module PeriodCriterion ZagierIntegral BBDR.Published
open ArithmeticLocalization.Local
open scoped Classical
noncomputable section
namespace ArtinRegulators
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 950
set_option maxRecDepth 4400

variable {F : Type} [Field F] [NumberField F] {i : ℕ} {η : ℝ}
    (K : ℕ → Type) [∀ n, AddCommGroup (K n)] [∀ n, Module ℚ (K n)]
    (ρ : ∀ j, K (j+2) →ₗ[ℚ] target F j)
    (ψ : ∀ j, NativeQuot F standard j →+ K (j+2))
    (hb : ∀ j, BBDR.Published.Borel F j (ρ j))
    (hg : ∀ j, BBDR.Published.Diagram F standard j (ρ j) (ψ j))

variable {G : Type} [Group G] [Fintype G]

/-- Read the periods at the embeddings in the G-orbit. -/
def periodOrbit (σ : G → (F →+* ℂ)) (q : ℚ) (z : CommonZ F i η) (j : Wt i) : G → ℂ :=
  fun g => (scaledPeriod q z j (σ g) : ℂ)

include hb hg in
/-- One localized sum serves for all weights and all parity-compatible
matrix coefficients simultaneously. The remaining rational generator
hypothesis is weight by weight. -/
theorem window_orbits (σ : G → (F →+* ℂ)) (o : Wt i → Orbit G)
    (t : ∀ j : Wt i, K (j.val+2))
    (ht : ∀ (j : Wt i) g,
      (coordinate F j.val (σ g) (ρ j.val (t j)) : ℂ) = (o j).period g)
    (hη : 0 < η) :
    ∀ᶠ X in atTop, ∃ (q : ℚ) (z : CommonZ F i η), 0 < q ∧
      (∀ a ∈ z.val.val.support, admissible η X a) ∧
      (∀ j : Wt i, Allowable j.val (rationalSum q z)) ∧
      ∀ j, periodOrbit σ q z j = (o j).period ∧ Realizes (o j) (periodOrbit σ q z j) := by
  filter_upwards [prescribe K ρ ψ hb hg i hη] with X hX
  obtain ⟨q,z,hq,hs,hz⟩ := hX t
  refine ⟨q,z,hq,hs,allowable_all q z,fun j => ?_⟩
  have e : periodOrbit σ q z j = (o j).period := by
    funext g
    rw [periodOrbit,hz,ht]
  exact ⟨e,e.symm ▸ (o j).realizes⟩

end ArtinRegulators
#print axioms ArtinRegulators.window_orbits
