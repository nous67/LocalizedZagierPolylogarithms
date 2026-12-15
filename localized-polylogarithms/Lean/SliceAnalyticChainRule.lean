import PeriodCriterion
import SliceTop

/-!
# Coordinatewise analytic functions on the slit polydisc

The slot with no index is the principal logarithm, and slot k in the
chain is Li_(k+1). The open ball of radius 1/2 around the midpoint is
a concrete chart valid for every finite set of complex coordinates.
-/
noncomputable section
open SliceTop PeriodCriterion Metric
open scoped Classical
namespace SliceAnalytic
set_option maxHeartbeats 1800000

variable {J : Type*}

def Admissible (U : Set (J → ℂ)) : Prop :=
  ∀ z ∈ U, ∀ i, z i ∈ Complex.slitPlane ∧ ‖z i‖ < 1

def point (N : ℕ) (z : J → ℂ) : Slot J N → ℂ
  | (j,none) => Complex.log (z j)
  | (j,some k) => polylog (k.val+1) (z j)

@[simp] theorem point_log (N : ℕ) (z : J → ℂ) (j : J) :
    point N z (SliceTop.U j) = Complex.log (z j) := rfl

@[simp] theorem point_chain {N : ℕ} (z : J → ℂ) (j : J) (k : Fin (N+1)) :
    point N z (chain j k) = polylog (k.val+1) (z j) := rfl

theorem scalar_disc {z : ℂ} (h : dist z (1/2) < 1/2) :
    z ∈ Complex.slitPlane ∧ ‖z‖ < 1 := by
  rw [dist_eq_norm] at h
  have h₁ := (Complex.abs_re_le_norm (z-1/2)).trans_lt h
  have h₂ := norm_add_le (z-1/2) (1/2)
  rw [sub_add_cancel] at h₂
  norm_num at h₁ h₂
  exact ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp h₁).1])),by linarith⟩

variable [Fintype J]

theorem admissible_ball {ρ : ℝ} (hρ : ρ ≤ 1/2) :
    Admissible (ball (fun _ : J => (1:ℂ)/2) ρ) := by
  intro z hz i
  exact scalar_disc ((dist_le_pi_dist z (fun _ : J => (1:ℂ)/2) i).trans_lt
    ((mem_ball.mp hz).trans_le hρ))

def projection (i : J) : (J → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i

theorem scalar_analytic {f : ℂ → ℂ} {z : J → ℂ} {i : J} (hf : AnalyticAt ℂ f (z i)) :
    AnalyticAt ℂ (fun y : J → ℂ => f (y i)) z :=
  AnalyticAt.comp' (f := projection i) hf ((projection i).analyticAt z)

theorem scalar_deriv {f : ℂ → ℂ} {d : ℂ} {z : J → ℂ} {i : J}
    (hf : HasDerivAt f d (z i)) (j : J) :
    fderiv ℂ (fun y : J → ℂ => f (y i)) z (Pi.single j 1) =
      if i = j then d else 0 := by
  have hh : HasFDerivAt (fun y : J → ℂ => f (y i)) (d • projection i) z :=
    HasDerivAt.comp_hasFDerivAt (f := projection i) z hf (projection i).hasFDerivAt
  rw [hh.fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change d * (Pi.single j (1:ℂ) : J → ℂ) i = _
  rw [Pi.single_apply,mul_ite,mul_one,mul_zero]

end SliceAnalytic
#print axioms SliceAnalytic.admissible_ball
#print axioms SliceAnalytic.scalar_analytic
#print axioms SliceAnalytic.scalar_deriv
