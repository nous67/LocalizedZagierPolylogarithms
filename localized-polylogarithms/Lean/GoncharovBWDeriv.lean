import GoncharovBWClosed
import GoncharovBWDerivReflect

/-! # Global differential and reflection of the Bloch–Wigner dilogarithm -/
open ZagierIntegral
namespace GoncharovBW

theorem D_deriv {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    HasFDerivAt (globalPeriod 2) (dBW z) z :=
  D_deriv_of D_closed hz h1

theorem D_reflect (z : ℂ) : globalPeriod 2 (1-z) = -globalPeriod 2 z :=
  D_reflect_of D_deriv z

end GoncharovBW
#print axioms GoncharovBW.D_deriv
#print axioms GoncharovBW.D_reflect
