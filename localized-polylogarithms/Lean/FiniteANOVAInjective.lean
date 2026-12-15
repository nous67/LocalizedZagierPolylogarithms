import FiniteANOVAIdentity
import DirectRatioDeltaTower

/-!
# Injectivity on actual conditional equation measures suffices
-/
noncomputable section
open NumberField Finset MeasureTheory WeightFive.FourierCount
open GlobalSieve MainData DirectLabels DirectLabels.Groups HeadGeometry JointPhysical
open scoped Classical
namespace FiniteANOVA
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 260000

variable {m n : ℕ} {F : Type} [Field F] [NumberField F] {J : Type} [Fintype J]
  (P : Family (Axis F) (Fin m)) (d : Coeff F) (G : Groups (Fin m) (4*n+2))
  (φ : (Fin m → Vec F) → J → ℝ)

theorem DirectInjective.positive
    (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
    (hc : ∀ j, ContinuousOn (fun z => φ z j) (Set.univ.pi P.Z))
    (hinj : DirectInjective P d G φ) :
    PositiveSlices (PairWeak.source P) (kernel P d G φ) := by
  intro k e
  exact DirectInjective.of_tower P d G φ hP hc hinj (fun T ht g hg S hs x hx =>
    G.density_tower T ht P d g hP hg S hs x hx) e

end FiniteANOVA
#print axioms FiniteANOVA.DirectInjective.positive
