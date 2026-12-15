import FiniteANOVAFill
import FiniteANOVALaw
import DirectRatioDeltaFinal
import MainMass

/-!
# The solution measure on every frozen box

The thin-limit construction applies on the compact product of surviving
labels. It yields a finite positive measure on the equation with the
prescribed density identity for every continuous test.
-/
noncomputable section
open NumberField Finset Filter MeasureTheory WeightFive.FourierCount Metric
open GlobalSieve MainData DirectLabels DirectLabels.Groups HeadGeometry JointPhysical
open scoped Classical Topology ComplexOrder
namespace FiniteANOVA
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 320

variable {k m r : ℕ} {F : Type} [Field F] [NumberField F]
  (P : Family (Axis F) (Fin m)) (d : Coeff F) (G : Groups (Fin m) r)
  (e : Fin k ↪ Fin m) (h : (fixedSet e).card < r)
  (u : FreeBox P e → ∀ j, ↥(P.Z j))
  (hP : ∀ j, ∀ y ∈ P.Z j, ∀ v, mixedEmbedding.normAtPlace v (TileApprox.chart F y) ≠ 0)
  (hu : ∀ z i, u z (e i) = z i)
  (hf : ∀ j ∈ fixedSet e, ∀ z y, u z j = u y j)

def residual (z : FreeBox P e) := dist (G.fullEquation d (fill P e u z)) 0
def ballFactor (ε : ℝ) := (series d).re / volume.real (ball (0:E F) ε)

structure Solution (ν : Measure (FreeBox P e)) : Prop where
  finite : IsFiniteMeasure ν
  supported : ∀ᵐ z ∂ν, G.fullEquation d (fill P e u z) = 0
  evaluate : ∀ (g : (Fin m → Vec F) → ℝ), ContinuousOn g (Set.univ.pi P.Z) →
    ∀ x : FreeBox P e, (∫ z, g (fill P e u z) ∂ν) =
      G.density (fixedSet e) h P d g (fill P e u x)

include hu hf hP

theorem free_limit (g : (Fin m → Vec F) → ℝ) (hg : ContinuousOn g (Set.univ.pi P.Z))
    (x : FreeBox P e) :
    Tendsto (thin (FreeLaw P e) (residual P d G e u) (ballFactor d) (g ∘ fill P e u))
      (𝓝[>] 0) (𝓝 (G.density (fixedSet e) h P d g (fill P e u x))) := by
  apply (G.frozenBall_limit _ h P d g hP hg _ (fill_mem P e u x)).congr'
  refine Eventually.of_forall fun ε => ?_
  rw [fullBall,← fill_map P e u hu hf x,
    (fill_closed P e u hu hf x).measurableEmbedding.setIntegral_map]
  rfl

theorem solution (x : FreeBox P e) :
    ∃ ν : Measure (FreeBox P e), Solution P d G e h u ν := by
  letI : ∀ j, CompactSpace ↥(P.Z j) := fun j => isCompact_iff_compactSpace.mp (P.compact j)
  have H := (fill_closed P e u hu hf x).continuous
  have hc : Continuous (residual P d G e u) :=
    ((G.fullEquation_continuous d).comp H).dist continuous_const
  have ha : ∀ ε, 0 < ε → 0 ≤ ballFactor d ε := fun ε _ =>
    div_nonneg (Complex.nonneg_iff.mp (MainMass.series_pos d).le).1 measureReal_nonneg
  have hl (g : FreeBox P e → ℝ) (hg : Continuous g) :
      ∃ b, Tendsto (thin (FreeLaw P e) (residual P d G e u) (ballFactor d) g) (𝓝[>] 0) (𝓝 b) := by
    have h₁ := free_limit P d G e h u hP hu hf _ (extendFree_cont P e hg) x
    rw [show extendFree P e g ∘ fill P e u = g from funext (extendFree_fill P e u hu g)] at h₁
    exact ⟨_,h₁⟩
  obtain ⟨ν,hν,hs,ht⟩ := thin_measure _ _ _ hc (fun _ => dist_nonneg) ha hl
  refine ⟨ν,hν,?_,?_⟩
  · simpa only [residual,dist_eq_zero] using hs
  intro g hg y
  exact tendsto_nhds_unique (ht _ (hg.comp_continuous H (fill_mem P e u)))
    (free_limit P d G e h u hP hu hf g hg y)

end FiniteANOVA
#print axioms FiniteANOVA.free_limit
#print axioms FiniteANOVA.solution
