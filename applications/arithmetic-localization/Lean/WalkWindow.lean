import ShortSlope
import ProductWindow

/-! Uniform costs for the integral-basis walk. Only d+1 convolutions
are needed since the long scale is at least the short scale squared. -/

noncomputable section
open NumberField Finset Real Filter WeightFive.FourierCount TraceCenter
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
namespace ArithmeticLocalization.Frequency.Inverse
variable {F : Type} [Field F] [NumberField F]

variable {W R V A B : ℝ}
def side (F : Type) [Field F] [NumberField F] (R : ℝ) :=
  2 * (TileApprox.bound F R + 1 + ((Module.finrank ℚ F : ℝ)+1)*2) + 1

def cost (F : Type) [Field F] [NumberField F] (R : ℝ) :=
  let d := Module.finrank ℚ F
  2 * (side F R)^d * 3^(d+1) * budget F R

theorem widthBound (F : Type) [Field F] [NumberField F] (hr : 0 < R) (hw : 1 ≤ W) :
    ((2 * (⌈TileApprox.bound F R * W⌉₊ + (Module.finrank ℚ F + 1) * ⌈W⌉₊) + 1 : ℕ) : ℝ)
      ≤ side F R * W := by
  have h := ProductWindow.ceil_le hw (show 0 ≤ TileApprox.bound F R from
    mul_nonneg (norm_nonneg _) hr.le)
  have hu : (⌈W⌉₊:ℝ) ≤ 2*W := by
    simpa only [one_mul,one_add_one_eq_two] using ProductWindow.ceil_le hw
      (show (0:ℝ) ≤ 1 by norm_num)
  push_cast
  unfold side
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) (Module.finrank ℚ F))]

theorem costBound (F : Type) [Field F] [NumberField F] (hr : 0 < R) (hw : 1 ≤ W)
    (hv : 0 < V) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    let d := Module.finrank ℚ F
    let M := d+1
    let N := 2 * (⌈TileApprox.bound F R * W⌉₊ + M * ⌈W⌉₊) + 1
    let C := A / W^d * (B / V^d * (N:ℝ)^d)
    2 * C * 3^M * budget F R * V^d ≤ cost F R * (A*B) := by
  intro d M N C
  have h := widthBound F hr hw
  have hh := budget_pos F hr
  have hw' := zero_lt_one.trans_le hw
  calc
    _ ≤ 2 * (A / W^d * (B / V^d * (side F R * W)^d)) * 3^M * budget F R * V^d := by
      unfold C
      gcongr
    _ = _ := by
      change _ = 2 * (side F R)^d * 3^M * budget F R * (A*B)
      rw [mul_pow]
      field_simp

end ArithmeticLocalization.Frequency.Inverse
#print axioms ArithmeticLocalization.Frequency.Inverse.costBound
