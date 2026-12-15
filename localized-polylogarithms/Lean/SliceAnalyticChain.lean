import SliceAnalyticDomain
import SliceAnalyticChainPoint
import SliceFractionCompare

/-!
# Algebraic independence of the actual analytic functions

Coordinate differentiation in the analytic ring verifies the four
denominator-cleared identities. The fraction field argument then gives
joint algebraic independence of all coordinates, logs and finite chains.
-/
noncomputable section
open SliceTop
open scoped Classical
namespace SliceAnalytic
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000

variable {J : Type*} [Fintype J] {U : Set (J → ℂ)}

def coord (U : Set (J → ℂ)) (i : J) : ring U :=
  mk (fun z => z i) ((projection i).analyticOnNhd U)

def chainValues (hu : Admissible U) (N : ℕ) (s : Slot J N) : ring U :=
  mk (fun z => point N z s) (point_analytic hu s)

def partialD (ho : IsOpen U) (j : J) : Derivation ℂ (ring U) (ring U) :=
  dir ho (Pi.single j 1)

@[simp] theorem ev_coord (x : U) (i : J) : ev x (coord U i) = x.val i := rfl
@[simp] theorem ev_chainValues (hu : Admissible U) (N : ℕ) (x : U) (s : Slot J N) :
    ev x (chainValues hu N s) = point N x.val s := rfl

theorem differential (U : Set (J → ℂ)) (ho : IsOpen U) (hu : Admissible U) (N : ℕ) :
    DomainDifferential (partialD ho) (coord U) (chainValues hu N) := by
  constructor
  · intro j i
    apply SliceAnalytic.ext
    intro z
    rw [partialD,coord,dir_mk,deriv_coord]
    split <;> rfl
  · intro j i
    apply SliceAnalytic.ext
    intro z
    change z.val j * (partialD ho j (chainValues hu N (SliceTop.U i))).val z = _
    rw [partialD,chainValues,dir_mk]
    refine (deriv_log hu z j i).trans ?_
    split <;> rfl
  · intro j i
    apply SliceAnalytic.ext
    intro z
    change (1 - z.val j) * (partialD ho j (chainValues hu N (chain i 0))).val z = _
    rw [partialD,chainValues,dir_mk]
    refine (deriv_first hu z j i).trans ?_
    split <;> rfl
  · intro j i l
    apply SliceAnalytic.ext
    intro z
    change z.val j * (partialD ho j (chainValues hu N (chain i l.succ))).val z = _
    rw [partialD,chainValues,dir_mk]
    refine (deriv_next hu z j i (l.val+1)).trans ?_
    split <;> rfl

theorem joint (hu : Admissible U) (ho : IsOpen U) (hc : IsConnected U) (N : ℕ) :
    AlgebraicIndependent ℂ (Sum.elim (chainValues hu N) (coord U)) := by
  letI := isDomain ho hc
  letI := charZero hc
  exact (differential U ho hu N).joint

theorem independent (hu : Admissible U) (ho : IsOpen U) (hc : IsConnected U) (N : ℕ) :
    AlgebraicIndependent ℂ (chainValues hu N) := by
  letI := isDomain ho hc
  letI := charZero hc
  exact (differential U ho hu N).independent

end SliceAnalytic
#print axioms SliceAnalytic.differential
#print axioms SliceAnalytic.joint
#print axioms SliceAnalytic.independent
