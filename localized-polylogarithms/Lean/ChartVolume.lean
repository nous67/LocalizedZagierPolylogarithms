import TileApprox
import FourierCount
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Discriminant normalization of the integral-basis chart

The mixed space carries product Lebesgue measure with ordinary area
measure on each complex place. A coordinate cube of side one thus has
image volume 2^(-r₂) √|disc F| under the integral-basis map.
-/
noncomputable section
open NumberField MeasureTheory WeightFive.FourierCount
open NumberField.mixedEmbedding (mixedSpace)
open scoped Classical

namespace ChartVolume
variable (F : Type) [Field F] [NumberField F]

def c : ℝ := (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)|

theorem covolume : c F = ZLattice.covolume (mixedEmbedding.integerLattice F) :=
  (mixedEmbedding.covolume_integerLattice F).symm

theorem pos : 0 < c F := by
  rw [covolume]
  exact ZLattice.covolume_pos _ _

theorem parallelepiped :
    volume ((mixedEmbedding.latticeBasis F).parallelepiped : Set (mixedSpace F)) =
      ENNReal.ofReal (c F) := by
  rw [covolume,ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (mixedEmbedding.fundamentalDomain_integerLattice F),
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped
      (mixedEmbedding.latticeBasis F) volume),measureReal_def]
  exact (ENNReal.ofReal_toReal (mixedEmbedding.latticeBasis F).parallelepiped.isCompact.measure_lt_top.ne).symm

theorem basis :
    (Pi.basisFun ℝ (Axis F)).map (TileApprox.chart F).toLinearEquiv =
      mixedEmbedding.latticeBasis F := by
  apply DFunLike.ext _ _
  intro i
  change (mixedEmbedding.latticeBasis F).equivFun.symm (Pi.basisFun ℝ (Axis F) i) = _
  apply (mixedEmbedding.latticeBasis F).equivFun.injective
  simp [Pi.single_apply]

theorem image :
    Measure.map (TileApprox.chart F) volume = (mixedEmbedding.latticeBasis F).addHaar := by
  rw [← addHaarMeasure_eq_volume_pi,← Module.Basis.parallelepiped_basisFun,
    ← Module.Basis.addHaar_def,Module.Basis.map_addHaar,basis]

theorem preserving :
    MeasurePreserving (TileApprox.chart F) (ENNReal.ofReal (c F) • volume) volume := by
  refine ⟨(TileApprox.chart F).continuous.measurable,?_⟩
  rw [Measure.map_smul,image,Module.Basis.addHaar_def,← parallelepiped]
  exact (Measure.addHaarMeasure_unique volume (mixedEmbedding.latticeBasis F).parallelepiped).symm

theorem integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : mixedSpace F → E) :
    (∫ v, f v) = c F • ∫ y : Axis F → ℝ, f (TileApprox.chart F y) := by
  have h := (preserving F).integral_comp (TileApprox.chart F).toHomeomorph.measurableEmbedding f
  rw [integral_smul_measure,ENNReal.toReal_ofReal (pos F).le] at h
  exact h.symm

theorem integral (f : mixedSpace F → ℂ) :
    (∫ v, f v) = c F • ∫ y : Axis F → ℝ, f (TileApprox.chart F y) :=
  integral_smul F f

end ChartVolume

#print axioms ChartVolume.covolume
#print axioms ChartVolume.pos
#print axioms ChartVolume.parallelepiped
#print axioms ChartVolume.basis
#print axioms ChartVolume.image
#print axioms ChartVolume.preserving
#print axioms ChartVolume.integral_smul
#print axioms ChartVolume.integral
