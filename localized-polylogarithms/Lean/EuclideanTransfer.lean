import Mathlib

/-!
# From Euclidean frequency coordinates to a product box

The Euclidean realization preserves Lebesgue volume, so an integral
of squared norms incurs no Jacobian factor. Since every coordinate
is bounded by the Euclidean norm, an inverse-norm decay bound transfers
to the supremum norm with the same constant and threshold.
-/
noncomputable section
open MeasureTheory

namespace EuclideanTransfer
variable {ι : Type*} [Fintype ι]

theorem norm_le (β : ι → ℝ) :
    ‖β‖ ≤ ‖(WithLp.toLp 2 β : EuclideanSpace ℝ ι)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  exact fun i => PiLp.norm_apply_le (WithLp.toLp 2 β : EuclideanSpace ℝ ι) i

theorem integral (g : (ι → ℝ) → ℝ) :
    (∫ v : EuclideanSpace ℝ ι, g (WithLp.ofLp v)) = ∫ β, g β :=
  (EuclideanSpace.volume_preserving_measurableEquiv ι).integral_comp
    (EuclideanSpace.measurableEquiv ι).measurableEmbedding g

theorem integrable {g : (ι → ℝ) → ℝ}
    (hi : Integrable (fun v : EuclideanSpace ℝ ι => g (WithLp.ofLp v))) : Integrable g :=
  (PiLp.volume_preserving_toLp ι).integrable_comp_of_integrable hi

theorem decay (f : (ι → ℝ) → ℂ) {K D : ℝ} (hD : 0 ≤ D)
    (hd : ∀ v : EuclideanSpace ℝ ι, K ≤ ‖v‖ → ‖f (WithLp.ofLp v)‖ ≤ D / ‖v‖) :
    ∀ β : ι → ℝ, K ≤ ‖β‖ → ‖f β‖ ≤ D / ‖β‖ := by
  intro β hb
  have he := norm_le β
  have ht := hd (WithLp.toLp 2 β) (hb.trans he)
  by_cases hz : β = 0
  · subst β
    simpa using ht
  exact ht.trans (div_le_div_of_nonneg_left hD (norm_pos_iff.mpr hz) he)

/-- Transfer both hypotheses for the Fourier tail estimate to the
original product coordinates. The threshold can be any real number. -/
theorem bound (f : (ι → ℝ) → ℂ) {K D E : ℝ} (hD : 0 ≤ D)
    (hi : Integrable (fun v : EuclideanSpace ℝ ι => ‖f (WithLp.ofLp v)‖^2))
    (hb : (∫ v : EuclideanSpace ℝ ι, ‖f (WithLp.ofLp v)‖^2) ≤ E)
    (hd : ∀ v : EuclideanSpace ℝ ι, K ≤ ‖v‖ → ‖f (WithLp.ofLp v)‖ ≤ D / ‖v‖) :
    Integrable (fun β => ‖f β‖^2) ∧ (∫ β, ‖f β‖^2) ≤ E ∧
      ∀ β : ι → ℝ, K ≤ ‖β‖ → ‖f β‖ ≤ D / ‖β‖ :=
  ⟨integrable (g := fun β => ‖f β‖^2) hi,
    (integral (fun β => ‖f β‖^2)).symm.trans_le hb, decay f hD hd⟩

end EuclideanTransfer
#print axioms EuclideanTransfer.norm_le
#print axioms EuclideanTransfer.integral
#print axioms EuclideanTransfer.integrable
#print axioms EuclideanTransfer.decay
#print axioms EuclideanTransfer.bound
