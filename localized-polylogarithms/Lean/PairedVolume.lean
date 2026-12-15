import HeadGeometry
import ChartVolume

/-!
# The actual volume factor in Euclidean head coordinates

Changing from Euclidean head coordinates to mixed-embedding coordinates
multiplies product Lebesgue volume by the integral lattice covolume, once
per independently integrated head.
-/
noncomputable section
open NumberField MeasureTheory WeightFive.FourierCount
open scoped Classical
open HeadGeometry (E coordinates)
namespace PairedVolume

variable (F : Type) [Field F] [NumberField F]

theorem preserving :
    MeasurePreserving (coordinates F) (ENNReal.ofReal (ChartVolume.c F) • volume) volume :=
  (ChartVolume.preserving F).comp ((PiLp.volume_preserving_ofLp (Axis F)).smul_measure _)

theorem image_volume (s : Set (E F)) :
    volume (coordinates F '' s) = ENNReal.ofReal (ChartVolume.c F) * volume s := by
  rw [← (preserving F).measure_preimage_emb (coordinates F).toHomeomorph.measurableEmbedding,
    Set.preimage_image_eq _ (coordinates F).injective, Measure.smul_apply]
  rfl

theorem image (s : Set (E F)) :
    volume.real (coordinates F '' s) =
      ZLattice.covolume (mixedEmbedding.integerLattice F) * volume.real s := by
  rw [measureReal_def,image_volume,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (ChartVolume.pos F).le,ChartVolume.covolume]
  rfl

theorem ball (r : ℝ) :
    volume.real (coordinates F '' Metric.ball (0 : E F) r) =
      ZLattice.covolume (mixedEmbedding.integerLattice F) * volume.real (Metric.ball (0 : E F) r) :=
  image F _

end PairedVolume

#print axioms PairedVolume.preserving
#print axioms PairedVolume.image_volume
#print axioms PairedVolume.image
#print axioms PairedVolume.ball
